/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Statements.Notions
import FourierMukai.Statements.Inputs

/-!
# GL26's headline results over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26).  The headline
results are theorems over the algebraic-space layer (`FourierMukai/AlgebraicSpace/`, on
AxiomMath/Stacks' definitions), each in the file of its subject; this module gathers their
vocabulary and lists them.

* `FourierMukai/Statements/Notions.lean`: the vocabulary (Noetherian, proper, flat, finite type,
  quasi-affine; `|X|`, closed points, representatives; the cube of Setup 2.20, `L(t')^*K`,
  `Φ_{L(t')^*K}`; "fully faithful / an equivalence on `D_qc`, `D^b_coh`"; `fm(K)`, `FM(K)`).
* `FourierMukai/Statements/Inputs.lean`, `FourierMukai/Statements/NonVacuity.lean`: non-vacuity of
  every hypothesis, with tagged AxiomMath inputs used only there.

## The results

* Theorem 1.2 (`thm:fm_locus`): `Openness.isOpen_FMLocus_fmLocus_and_preimage_eq`
* Theorem 1.3 (`thm:stacky_all_coincide`): `Properness.isRelativelyPerfect_tfae`
* Theorem 1.6 (`introthm:descent_ascent`): `DescentAscent.tfae_descentAscent_closedFibres`
* Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`):
  `Elliptic.isEquivalenceOn_transformOver_idealSheaf`
* Corollary 6.18 (`cor:noetherian_base_change_for_relative_perfectness`):
  `Dbcoh.isRelPerfOver_baseChangeKernel_of_isNoetherianSpace`
* Theorem 10.13 (`thm:descent_ascent`): `DescentAscent.tfae_descentAscent`
* Lemma 12.2 (`lem:independence_for_rep_with_ff_or_eq`):
  `Openness.fFOrEquivOn_fibreTransform_iff_of_point_eq`
* Theorem 12.3 (`thm:openness_for_equivalence_fullfaithful_dbcoh`):
  `Openness.isOpen_FMLocus_and_isOpen_fmLocus`
* Corollary 12.4 (`cor:deform`): `Openness.preimage_fmLocus_eq_and_preimage_FMLocus_eq`
* Theorem 12.9 (`thm:fm_locus_weak_approx`): `Openness.isOpen_FMLocus_and_preimage_FMLocus_eq`

## Common conventions

* GL26's base algebraic space is `S'`, an object of `AlgebraicSpaces B S hS`; `Y₁ ×_{S'} Y₂` is
  `pullback f₁ f₂`; `K ∈ D(Y₁ ×_{S'} Y₂)`.
* **Setup 2.20** (`setup:fm_cube_pullback`): `t : T ⟶ S'` a morphism of Noetherian algebraic
  spaces and `f_i : Y_i ⟶ S'` proper and flat.  A statement that does not mention `T` takes
  only `S'` Noetherian (the existence of some Noetherian `T ⟶ S'` is automatic, `T = S'`).
* "relatively perfect over `Y_i`": `IsRelativelyPerfect` (Definition 4.1) for the projection
  onto `Y_i`.  GL26's Definition 4.1 includes `K ∈ D_qc`; the statements also state `Dqc K`
  explicitly where the paper writes `K ∈ D_qc(Y₁ ×_S Y₂)`.
* "pseudocoherent": `IsPseudoCoherent` (Stacks 08FT); `D^b_coh`: `DbCoh`.
* A "resp." statement is stated once for `equiv : Bool` (`FFOrEquivOn`): `false` reads
  "fully faithful", `true` reads "an equivalence".
* The Noetherian hypotheses take `hZ : B.Contains (⊤_ Scheme)` (see `Notions.lean`; always
  satisfied, AxiomMath's `BigFppfSite.contains_terminal`).
* Hypotheses and conclusions are read through the conventions of `Notions.lean` (AxiomMath's model
  of `|X|` and of its representatives; "on `D_qc`" and "on `D^b_coh`" as restriction to full
  subcategories).
-/
