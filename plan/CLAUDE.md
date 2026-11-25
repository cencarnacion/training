# Personal study plan

This folder tracks a personal study plan. Plain Org-mode files (the user reads them in Emacs), no other tooling. CLAUDE.md itself stays Markdown.

- `PLAN.org` — goals, current focus, tracks (related subjects grouped to be studied together), per-track book lists (status emoji, book, role · progress like `Ch 3 §2`), backlog. Update "Last updated" when editing. Full bibliography: `~/etc/bibliography/bibliography.bib` (1000+ entries, mixed/outdated — look up books there, do not bulk-import).
- `LOG.org` — session log, newest first: `* <YYYY-MM-DD Day> — <duration> — <track/unit>` (Org timestamp) with `Problems:` (attempted / cold), `Stuck on:`, `Next:` bullets.
- `notes/<track>.org` — one per track: one heading per unit (`** TODO Unit N`, keywords `TODO STARTED HOLD | DONE` declared via `#+todo:`) listing paired chapters, techniques to drill and a mastery check as bullets; a **Problem log** Org table (date, unit, technique, problem source, cold?, outcome), free notes.

The user has formal coursework in most of these subjects; the gap is mastering techniques, not exposure. Plan and track in problems solved and mastery checks passed, not pages read. A unit is DONE only when its mastery check passes.

Lean: /Mathematics in Lean/ (MIL) lives outside this repo at `~/src/mathematics_in_lean` (upstream clone, user's work on branch `work`). It is a companion across tracks, not a track; the chapter → track pairing is in PLAN.org under "Lean companion". Log MIL exercises in the relevant track's Problem log with source like `MIL C09 S01 ex 3`. Do not copy MIL or Mathlib into this repo.

When the user reports studying something: add a LOG.org entry, add solved problems to the track's Problem log, update the book's status/progress in PLAN.org and the unit's TODO keyword in the track note, and adjust "Current focus" if it changed. The user prefers interleaving related subjects within a track over finishing one book/subject sequentially.
Use absolute dates (YYYY-MM-DD).

Org conventions: `*bold*`, `/italic/`, `=code=`, links `[[file:notes/x.org][text]]`, comments start with `# `. Keep tables narrow; prefer lists. Book status in PLAN.org lists uses ⚪ 🟡 🟢 ⏸️.
