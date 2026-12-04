-- Companion to bird-tfwh-recursion-schemes.tex: every program in the
-- article, plus checks of the laws on all small lists.
-- Run with:  runghc bird-tfwh-recursion-schemes.hs
module Main where

import Data.List (inits, tails, sort)

-- Section 1: a fold replaces constructors ------------------------------

data Nat = Zero | Succ Nat deriving (Eq, Show)

foldN :: (b -> b) -> b -> Nat -> b
foldN f e Zero     = e
foldN f e (Succ n) = f (foldN f e n)

toNat :: Int -> Nat
toNat 0 = Zero
toNat n = Succ (toNat (n - 1))

fromNat :: Nat -> Int
fromNat = foldN (+ 1) 0

plus, times :: Nat -> Nat -> Nat
plus m  = foldN Succ m
times m = foldN (plus m) Zero

data NEList a = One a | Cons a (NEList a)

foldNE :: (a -> b -> b) -> (a -> b) -> NEList a -> b
foldNE f g (One x)     = g x
foldNE f g (Cons x xs) = f x (foldNE f g xs)

data BinTree a = Leaf a | Fork (BinTree a) (BinTree a) deriving (Eq, Show)

foldBT :: (a -> b) -> (b -> b -> b) -> BinTree a -> b
foldBT l f (Leaf x)   = l x
foldBT l f (Fork u v) = f (foldBT l f u) (foldBT l f v)

labels :: BinTree a -> [a]
labels = foldBT (: []) (++)

size, depth :: BinTree a -> Int
size  = foldBT (const 1) (+)
depth = foldBT (const 0) (\m n -> 1 + max m n)

-- Section 2: fusion and tupling -----------------------------------------

cp :: [[a]] -> [[a]]
cp = foldr f [[]] where f xs yss = [x : ys | x <- xs, ys <- yss]

mean :: [Double] -> Double
mean xs = s / fromIntegral n
  where (s, n) = foldr (\x (s', n') -> (x + s', n' + 1 :: Int)) (0, 0) xs

-- Section 3: left folds as right folds ----------------------------------

foldlR :: (b -> a -> b) -> b -> [a] -> b
foldlR f e xs = foldr (\x k acc -> k (f acc x)) id xs e

revcat :: [a] -> [a] -> [a]
revcat = foldr (\x k -> k . (x :)) id

scanlSpec :: (b -> a -> b) -> b -> [a] -> [b]
scanlSpec f e = map (foldl f e) . inits

-- Section 4: maximum segment sum ----------------------------------------

segments :: [a] -> [[a]]
segments = concat . map inits . tails

mssSpec, mss, mss1 :: [Int] -> Int
mssSpec = maximum . map sum . segments
mss     = maximum . scanr (@) 0 where x @ y = 0 `max` (x + y)
mss1    = fst . foldr h (0, 0)
  where h x (m, y) = let y' = 0 `max` (x + y) in (m `max` y', y')

-- Section 5: unfolds and hylomorphisms -----------------------------------

unfoldBT :: (b -> Either a (b, b)) -> b -> BinTree a
unfoldBT g s = case g s of
  Left x       -> Leaf x
  Right (t, u) -> Fork (unfoldBT g t) (unfoldBT g u)

halve :: [a] -> ([a], [a])
halve xs = (take m xs, drop m xs) where m = length xs `div` 2

build :: [a] -> BinTree a            -- nonempty lists only
build = unfoldBT step
  where step [x] = Left x
        step xs  = Right (halve xs)

merge :: Ord a => [a] -> [a] -> [a]
merge [] ys = ys
merge xs [] = xs
merge (x:xs) (y:ys) | x <= y    = x : merge xs (y:ys)
                    | otherwise = y : merge (x:xs) ys

hyloBT :: (a -> c) -> (c -> c -> c) -> (b -> Either a (b, b)) -> b -> c
hyloBT l f g s = case g s of
  Left x       -> l x
  Right (t, u) -> f (hyloBT l f g t) (hyloBT l f g u)

msort, msort' :: Ord a => [a] -> [a]   -- nonempty lists only
msort  = foldBT (: []) merge . build
msort' = hyloBT (: []) merge step
  where step [x] = Left x
        step xs  = Right (halve xs)

-- Quicksort as a hylomorphism through node-labelled trees (Exercise 10)
data Tree a = Null | Node (Tree a) a (Tree a)

foldT :: c -> (c -> a -> c -> c) -> Tree a -> c
foldT n f Null         = n
foldT n f (Node l x r) = f (foldT n f l) x (foldT n f r)

unfoldT :: (b -> Maybe (b, a, b)) -> b -> Tree a
unfoldT g s = case g s of
  Nothing        -> Null
  Just (t, x, u) -> Node (unfoldT g t) x (unfoldT g u)

qsort :: Ord a => [a] -> [a]
qsort = foldT [] (\l x r -> l ++ [x] ++ r) . unfoldT split
  where split []     = Nothing
        split (x:xs) = Just ([y | y <- xs, y < x], x, [y | y <- xs, x <= y])

-- Checks -------------------------------------------------------------------

-- all lists of length <= n over the given alphabet
listsUpTo :: Int -> [a] -> [[a]]
listsUpTo n as = concat [sequence (replicate k as) | k <- [0 .. n]]

check :: String -> Bool -> IO ()
check name ok = putStrLn ((if ok then "ok    " else "FAIL  ") ++ name)

main :: IO ()
main = do
  let xss  = listsUpTo 6 [-3, -1, 0, 2, 5] :: [[Int]]
      ne   = filter (not . null) xss
      nats = [0 .. 6]
      dbl  = (* 2)
  check "plus/times via foldN" $
    and [ fromNat (plus (toNat m) (toNat n)) == m + n
       && fromNat (times (toNat m) (toNat n)) == m * n | m <- nats, n <- nats ]
  check "foldN Succ Zero = id" $ and [ foldN Succ Zero (toNat n) == toNat n | n <- nats ]
  check "foldr (:) [] = id" $ all (\xs -> foldr (:) [] xs == xs) xss
  check "foldBT Leaf Fork = id; labels . build = id" $
    and [ foldBT Leaf Fork t == t && labels t == xs | xs <- ne, let t = build xs ]
  check "size/depth of build" $
    and [ size (build xs) == length xs && depth (build xs) <= length xs | xs <- ne ]
  check "fusion: double . sum = foldr ((+) . double) 0" $
    all (\xs -> dbl (sum xs) == foldr ((+) . dbl) 0 xs) xss
  check "fusion: foldr f a . map g = foldr (f . g) a" $
    all (\xs -> foldr (-) 7 (map dbl xs) == foldr ((-) . dbl) 7 xs) xss
  check "Bird 6.D: length . cp = product . map length" $
    and [ length (cp yss) == product (map length yss)
        | yss <- listsUpTo 3 [[], [1], [1, 2 :: Int], [3, 4, 5]] ]
  check "tupling: (foldr f a, foldr g b) = foldr h (a,b)" $
    and [ (foldr (+) 0 xs, foldr max 0 xs)
          == foldr (\x (y, z) -> (x + y, max x z)) (0, 0) xs | xs <- xss ]
  check "mean in one pass" $ mean [1, 2, 3, 6] == 3
  check "foldl = foldr (flip f) . reverse" $
    all (\xs -> foldl (-) 7 xs == foldr (flip (-)) 7 (reverse xs)) xss
  check "foldl as a higher-order foldr" $ all (\xs -> foldlR (-) 7 xs == foldl (-) 7 xs) xss
  check "revcat xs ys = reverse xs ++ ys" $
    and [ revcat xs ys == reverse xs ++ ys | xs <- xss, ys <- [[], [9, 8]] ]
  check "scanl = map (foldl f e) . inits" $
    all (\xs -> scanl (-) 7 xs == scanlSpec (-) 7 xs) xss
  check "scanr = map (foldr f e) . tails" $
    all (\xs -> scanr (-) 7 xs == map (foldr (-) 7) (tails xs)) xss
  check "scanl (+) 0 = foldr f [0], f x ys = 0 : map (x+) ys" $
    all (\xs -> scanl (+) 0 xs == foldr (\x ys -> 0 : map (x +) ys) [0] xs) xss
  check "mss: spec = scanr version = single foldr" $
    all (\xs -> mssSpec xs == mss xs && mss xs == mss1 xs) xss
  check "Bird's example: mss [-1,2,-3,5,-2,1,3,-2,-2,-3,6] = 7" $
    mss [-1, 2, -3, 5, -2, 1, 3, -2, -2, -3, 6] == 7
  check "msort = hylo = sort" $ all (\xs -> msort xs == sort xs && msort' xs == sort xs) ne
  check "qsort = sort" $ all (\xs -> qsort xs == sort xs) xss
