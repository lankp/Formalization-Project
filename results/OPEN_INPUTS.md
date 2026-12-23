# Open inputs of the older layer

This file lists every named hypothesis of the tree: the structures and `Prop`s that a declaration
takes as an argument in place of a proof (`…Input`, `…Interface`, and the few named `Prop`s of
the same kind).  The open ones are the three `Prop`s of the abstract Fourier–Mukai cube
(`FourierMukai/BaseChange/IntegralTransformCube.lean`, §2).  They are open items, not permitted
inputs (`AGENTS.md`, hard rule 2), and no numbered result of a formalized manuscript depends on them: no declaration
that `results/COVERAGE.md` or a `@[paper]` tag names for a numbered result of a manuscript takes
one of the open inputs below.

Marks in the consumer columns: **[P]** a declaration pinned in a
`results/statement-baseline*.txt`, **[A]** one with a `#print axioms` line in
`FourierMukaiTest/Audit.lean` or `FourierMukaiTest/AuditSpaces.lean`.

## 1. Inputs of `FourierMukaiSpaces`

The two AxiomMath tiers have 37 tagged AxiomMath inputs (`def …Input : Prop`, each an AxiomMath
theorem stated verbatim), in the `Inputs.lean` of each area.  All are proved in
`FourierMukaiFull` by the AxiomMath declarations they name.  `python3 scripts/verify_sources.py
inputs` checks this (37 propositions, all proved).  Wave A removes them, merging the `…Inputs.lean` modules with their
`…Discharge.lean` twins so that each consumer uses the AxiomMath theorem by name ([`STACKS_POLICY.md`](STACKS_POLICY.md)).

## 2. Open named hypotheses: the Fourier–Mukai cube on `D(𝒪)`

None of these is inhabited in the tree.  `FourierMukai/BaseChange/IntegralTransformCube.lean`
renders GL26 Setup 2.20 (`setup:fm_cube_pullback`) for a `TensorPullPushData P`.

| name (file) | assumes | consumers | GL26 / LP26 |
|---|---|---|---|
| `FMCube.FlatBaseChangeLeft`, `FMCube.FlatBaseChangeRight` (`IntegralTransformCube.lean`) | the base change map `θ` of GL26 Lemma-Definition 7.13 is invertible on all of `P.obj` for the face `sq₁`, resp. `sq₂` (Stacks 08IR) | `isIso_beta`, `betaIso`, **[A]** `nonempty_betaIso` (Left); `isIso_alpha`, `alphaIso`, **[A]** `nonempty_alphaIso` (Right); **[A]** `mateEquiv_alphaIso_hom_eq_betaIso_hom` (both) | abstract forms of GL26 Lemmas 6.11 and 10.1.  Over algebraic spaces flat base change holds on `D_qc`, not on all of `D(𝒪)`, so these `Prop`s are not instantiated: `FourierMukai/BaseChange/Cube.lean` uses their `D_qc` forms, which are proved (`SpacesVerified.isIso_alpha_app_of_isFlat_unconditional`, `SpacesVerified.isIso_beta_app_of_qcqs`) |
| `FMCube.ProjectionFormula` (`IntegralTransformCube.lean`) | the projection map `R t'_* E ⊗ K ⟶ R t'_*(E ⊗ L t'^* K)` is invertible for every `K` (Stacks 08IN) | `isIso_beta`, `betaIso`, **[A]** `nonempty_betaIso`, **[A]** `mateEquiv_alphaIso_hom_eq_betaIso_hom` | as above (GL26 Lemma 10.1) |

## 3. Not hypotheses

Matched by the name search but not taken in place of a proof:
* setup and interface data that a theorem instantiates: `PullPushData`, `TensorPullPushData`
  (instantiated over algebraic spaces in `FourierMukai/BaseChange/PullPush.lean` and
  `FourierMukai/BaseChange/Cube.lean`), `FMCube`, `OpenClosedFrame`,
  `PaperSetupMainMinimal`;
* data that is constructed: `DerivedFreeCoproductData`;
* properties: `CompactHomZeroAtTop`, `AffineCompactHomZeroAtTop`,
  `RelativeWeakApprox.Affine.IdealSupportedH0Cover` (proved for principal supports,
  `idealSupportedH0Cover_supportedGenerator`, and for finite lists, `idealSupportedH0Cover_koszulListData`),
  `InPreferredClass`.
