# Module moves

[`module-moves.tsv`](module-moves.tsv) maps every module that moved when the code was arranged by
subject (`FORMALIZATION.md`, "Where the subjects are") to its current name: the libraries `Spaces`,
`SpacesVerified` and `WeakApprox` became the folders of `FourierMukai/` and the root files
`FourierMukaiSpaces.lean` and `FourierMukaiFull.lean`; `FourierMukai/Prelim/` and the subject
folders of `FourierMukai/` were renamed by subject; the statement checks, audits and tag listings
moved to `FourierMukaiTest/`.  `FourierMukai/Scheme/` did not move.  Declarations and namespaces
kept their names.

A branch started before the move is brought up to date by moving its new files by the same table
and rewriting its imports, e.g.

```bash
while IFS=$'\t' read -r old new; do
  [ "$old" = "old module" ] && continue
  grep -rlw --include="*.lean" "import $old" . | xargs -r sed -i "s/^import ${old//./\\.}\$/import $new/"
done < artifacts/layout/module-moves.tsv
```
