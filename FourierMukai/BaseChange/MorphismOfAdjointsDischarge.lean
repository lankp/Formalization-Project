/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.BaseChange.Cube
import FourierMukai.BaseChange.MorphismOfAdjoints
import FourierMukai.Mates.DeltaQc
import FourierMukai.Mates.Monoidal
import FourierMukai.Mates.MonoidalPseudofunctor
import FourierMukai.Mates.MonoidalPull
import FourierMukai.Mates.Qcqs
import FourierMukaiSpaces
import FourierMukai.BaseChange.Discharge
import FourierMukai.AlgebraicSpace.DqcFunctors
import FourierMukai.Mates.Discharge
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTensorCoherence

/-!
# GL26 Lemma 2.13 (`Δ` and monoidal parts) and Lemma 10.2 over algebraic spaces, unconditional

Guisado Villalgordo–Lank (GL26):

* the tagged input `Spaces.Mates.PullTensorAssocInput` (Stacks 07A4 with 0FPT: the isomorphism of
  07A4 is compatible with the associators of `⊗^L`) is discharged by AxiomMath's
  `smallEtaleDerivedPullbackTensorIso_associativity` (`pullTensorAssoc`);
* **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal part: `Lg^*` is a monoidal functor on
  `D(𝒪)` and on `D_qc` (`pullMonoidal_unconditional`, `pullQcMonoidal_unconditional`, with the
  tensor structure the isomorphism of 07A4: `pullQcMonoidal_unconditional_δ_hom`);
* **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`) on `D_qc`, the form from
  flatness (`isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat_unconditional`: `α^K` (Lemma 6.11),
  `β^K` (Lemma 10.1) are isomorphisms and mates).

The `Δ` part of Lemma 2.13 and the mate equation, counit and unit squares of Lemma 10.2 assume
nothing: they are `Spaces.Mates.dqcRestriction_pull_isTriangulated` and its neighbours
(`FourierMukai/Mates/DeltaQc.lean`) and `Spaces.BaseChange.mateEquiv_alphaQc_eq_betaQc` and its
neighbours (`FourierMukai/BaseChange/MorphismOfAdjoints.lean`).

The statements are those of `FourierMukai/Mates/MonoidalPull.lean`,
`FourierMukai/Mates/DeltaQc.lean` and `FourierMukai/BaseChange/MorphismOfAdjoints.lean`, with their
inputs proved in `FourierMukaiFull`.

## Main results

* `pullTensorAssoc`: Stacks 07A4 with 0FPT.
* `pullPushDataQc`: Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`).
* `pullMonoidal_unconditional`: Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`).
* `pullQcMonoidal_unconditional`: Lemma 2.13 (`lem:spacey_Lipman_Hashimoto`).
* `pullQcMonoidal_unconditional_δ_hom`: The tensor structure map of `pullQcMonoidal_unconditional`
  is the isomorphism of Stacks 07A4.
* `isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat_unconditional`: Lemma 10.2
  (`lem:integral_transform_is_morphism_of_adjoints`), from flatness.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

/- `pullPseudofunctor` is a `def` (see its docstring); the proofs of this file read its components
through instance search, so it is reducible here. -/
set_option allowUnsafeReducibility true in
attribute [local reducible] RelativeFM.Spaces.BaseChange.pullPseudofunctor

open RelativeFM.Spaces RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

section Input

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 07A4 with 0FPT**, proved: the isomorphism `Lg^*(A ⊗^L A') ≅ Lg^*A ⊗^L Lg^*A'` is
compatible with the associators (AxiomMath's `smallEtaleDerivedPullbackTensorIso_associativity`). -/
theorem pullTensorAssoc : Mates.PullTensorAssocInput B S hS := by
  intro X X' g A A' A''
  exact smallEtaleDerivedPullbackTensorIso_associativity g A A' A''

end Input

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Lemma 2.13, monoidal part -/

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the adjoint pair of pseudofunctors,
unconditional: on the category `Sp` of quasi-compact quasi-separated algebraic spaces,
`X ↦ D_qc(X)` with `f ↦ Lf^*`, `f ↦ Rf_*`, their composition isomorphisms, the adjunctions
`Lf^* ⊣ Rf_*` and the conjugacy of the composition isomorphisms form a `PullPushData`
(`Spaces.Mates.dqcPullPushData` with Stacks 08F4 and 08FA proved). -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(adjoint pair of pseudofunctors)"]
abbrev pullPushDataQc (hZ : B.Contains (⊤_ Scheme.{u})) :
    BaseChangeMates.PullPushData (Sp B S hS hZ) :=
  dqcPullPushData hZ

section Monoidal

variable {X X' : AlgebraicSpaces B S hS}

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal, unconditional: `Lg^*` is a monoidal
functor on `D(𝒪)` (`Spaces.Mates.pullMonoidal` with its input proved). -/
@[instance_reducible]
def pullMonoidal_unconditional (g : X' ⟶ X) :
    @Functor.Monoidal (D B S hS X) _ (monoidalD X) (D B S hS X') _ (monoidalD X') (pull g) :=
  pullMonoidal (pullTensorAssoc B S hS) g

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal, unconditional: `Lg^*` is a monoidal
functor on `D_qc` (`Spaces.Mates.pullQcMonoidal` with its inputs proved). -/
@[instance_reducible, paper GL26 "lem:spacey_Lipman_Hashimoto" "(monoidal, f^*)"]
def pullQcMonoidal_unconditional (g : X' ⟶ X) :
    @Functor.Monoidal _ _ (monoidalDqc X) _ _ (monoidalDqc X')
      (Spaces.pullQc g) :=
  pullQcMonoidal (pullTensorAssoc B S hS) g

/-- The tensor structure map of `pullQcMonoidal_unconditional` is the isomorphism of Stacks
07A4. -/
theorem pullQcMonoidal_unconditional_δ_hom (g : X' ⟶ X) (K L : (Spaces.Dqc X).FullSubcategory) :
    (@Functor.OplaxMonoidal.δ _ _ (monoidalDqc X) _ _
        (monoidalDqc X') _
        (pullQcMonoidal_unconditional g).toOplaxMonoidal K L).hom =
      (smallEtaleDerivedPullbackTensorIso g).hom.app (K.obj, L.obj) :=
  rfl

end Monoidal

/-! ### Lemma 2.13, `Δ` part -/

section Delta

variable {hZ : B.Contains (⊤_ Scheme.{u})} {X Y Z : Sp B S hS hZ} (f : X ⟶ Y) (g : Y ⟶ Z)

end Delta

/-! ### Lemma 10.2 -/

section Lemma102

variable {C : FMCube (AlgebraicSpaces B S hS)} (hC : PushQcqs C) {K : D B S hS C.Y₁₂}
  (hK : Spaces.Dqc C.Y₁₂ K)

/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`) for algebraic spaces,
unconditional: in a cube of algebraic spaces with `f'₁`, `f'₂` flat and `f'₁`, `g'₁`, `t₁`, `t₂`,
`t'` quasi-compact and quasi-separated, for `K ∈ D_qc(Y₁ ×_S Y₂)`, `α^K` (Lemma 6.11) and `β^K`
(Lemma 10.1) are isomorphisms of functors between the categories `D_qc` and are mates
(`Spaces.BaseChange.isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat` with its inputs proved). -/
@[paper GL26 "lem:integral_transform_is_morphism_of_adjoints"
  "cube hypotheses in place of Setup 2.20, with α^K and β^K invertible"]
theorem isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat_unconditional (hfl₁ : IsFlat B S hS
    C.f'₁.hom)
    (hfl₂ : IsFlat B S hS C.f'₂.hom) (hqc : IsQuasiCompact B S hS C.t'.hom)
    (hqs : IsQuasiSeparated B S hS C.t'.hom) :
    IsIso (alphaQc hC hK) ∧
      IsIso (betaQc hC hK) ∧
      mateEquiv (adjQc C.t₁ hC.qc_t₁ hC.qs_t₁)
          (adjQc C.t₂ hC.qc_t₂ hC.qs_t₂)
          (alphaQc hC hK) =
        betaQc hC hK :=
  isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat
      hC hK
    (flatBaseChange B S hS) (compIsoAgree B S hS) (tag08IR B S hS) (torIndependentOfFlat B S hS)
    (torIndependentSymm B S hS) (tag08IN B S hS) hfl₁ hfl₂ hqc hqs

end Lemma102

end RelativeFM.SpacesVerified
