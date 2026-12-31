/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/ClosedImmersionKernel.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.LeftTensorNotation
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaDerived
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SheavesOfModules.TensorExactness
public import SchemeTheory.CohomologyOfSchemes.Devissage
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated

/-!
# The kernel of a closed subscheme

Let `s : Z ⟶ X ×_S Y` be a closed immersion. The Fourier-Mukai functor of the kernel `Rs_*𝒪_Z` is
`L(pr₁ ∘ s)^* ⋙ R(pr₂ ∘ s)_*`. If `s` is a section of `pr₂`, it is `L(pr₁ ∘ s)^*`. This is the
general form of the computation for the diagonal in [Stacks, Tag 0FYV].

## Main definitions

* `AlgebraicGeometry.dtenLeftUnitIso`: `𝒪_W ⊗^𝐋 - ≅ 𝟭`.
* `AlgebraicGeometry.dpushIdIso`, `AlgebraicGeometry.dpullIdIso`: `R(𝟙_W)_* ≅ 𝟭` and
  `L(𝟙_W)^* ≅ 𝟭`.
* `AlgebraicGeometry.dtenDerivedPushforwardUnitIso`: `- ⊗^𝐋 Rs_*𝒪_Z ≅ Ls^* ⋙ Rs_*`.
* `AlgebraicGeometry.fourierMukaiDerivedPushforwardUnitIso`: the functor of the kernel `Rs_*𝒪_Z`.
* `AlgebraicGeometry.fourierMukaiIsoDerivedPullbackOfIsSection`,
  `AlgebraicGeometry.fourierMukaiIsoDerivedPullbackOfCompSndEqId`: the case of a section of
  `pr₂`, for a closed immersion and for `X` separated over `S`.

## References

* [Stacks Project, Tag 0FYV](https://stacks.math.columbia.edu/tag/0FYV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite
open DCAG.SheafOfModules.DerivedMonoidal

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### The structure sheaf in degree zero as the monoidal unit -/

/-- `𝒪_W ⊗^𝐋 - ≅ 𝟭`, for `𝒪_W` in degree zero. -/
def dtenLeftUnitIso (W : Scheme.{u}) :
    dtenLeft W (derivedUnitObject W) ≅ 𝟭 (DerivedCategory W.Modules) :=
  letI : MonoidalCategory (DerivedCategory W.Modules) :=
    canonicalDerivedMonoidal W.toRingedSpace.sheaf
  eqToIso (congrArg (dtenLeft W)
      (tensorUnit_canonicalDerivedMonoidal W.toRingedSpace.sheaf).symm) ≪≫
    MonoidalCategory.leftUnitorNatIso (DerivedCategory W.Modules)

/-! ### Derived functors along identities and composites -/

/-- `R(𝟙_W)_*` is the derived direct image along the identity of the ringed space `W`. -/
theorem dpush_id_eq (W : Scheme.{u}) :
    dpush (𝟙 W) = derivedPushforward (𝟙 W.toRingedSpace) :=
  rfl

/-- `L(𝟙_W)^*` is the derived pullback along the identity of the ringed space `W`. -/
theorem dpull_id_eq (W : Scheme.{u}) :
    dpull (𝟙 W) = derivedPullback (𝟙 W.toRingedSpace) :=
  rfl

/-- The derived pullback along a composition of morphisms of schemes, on ringed spaces. -/
theorem dpull_comp_eq {U V W : Scheme.{u}} (p : U ⟶ V) (q : V ⟶ W) :
    derivedPullback (p.toLRSHom.toShHom ≫ q.toLRSHom.toShHom) = dpull (p ≫ q) :=
  congrArg (fun m : U.toRingedSpace ⟶ W.toRingedSpace ↦ derivedPullback m) (shHom_comp p q).symm

/-- The derived direct image along a composition of morphisms of schemes, on ringed spaces. -/
theorem dpush_comp_eq {U V W : Scheme.{u}} (p : U ⟶ V) (q : V ⟶ W) :
    derivedPushforward (p.toLRSHom.toShHom ≫ q.toLRSHom.toShHom) = dpush (p ≫ q) :=
  congrArg (fun m : U.toRingedSpace ⟶ W.toRingedSpace ↦ derivedPushforward m) (shHom_comp p q).symm

/-- `R(𝟙_W)_* ≅ 𝟭`. -/
def dpushIdIso (W : Scheme.{u}) : dpush (𝟙 W) ≅ 𝟭 (DerivedCategory W.Modules) :=
  eqToIso (dpush_id_eq W) ≪≫
    DCAG.Cohomology.DerivedPushforwardAssociativity.derivedPushforwardIdIso W.toRingedSpace

/-- `L(𝟙_W)^* ≅ 𝟭`. -/
def dpullIdIso (W : Scheme.{u}) : dpull (𝟙 W) ≅ 𝟭 (DerivedCategory W.Modules) :=
  eqToIso (dpull_id_eq W) ≪≫
    DCAG.Cohomology.DerivedPushforwardAssociativity.derivedPullbackIdIso W.toRingedSpace

/-! ### The two composites through a morphism into the product -/

section Product

variable {S X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (s : Z ⟶ Limits.pullback f g)

/-- `L pr_1^* ⋙ Ls^* ≅ L(pr₁ ∘ s)^*`. -/
def dpullCompFstIso :
    dpull (Limits.pullback.fst f g) ⋙ dpull s ≅ dpull (s ≫ Limits.pullback.fst f g) :=
  DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical
      s.toLRSHom.toShHom (Limits.pullback.fst f g).toLRSHom.toShHom ≪≫
    eqToIso (dpull_comp_eq s (Limits.pullback.fst f g))

/-- `Rs_* ⋙ R pr_{2,*} ≅ R(pr₂ ∘ s)_*`. -/
def dpushCompSndIso :
    dpush s ⋙ dpush (Limits.pullback.snd f g) ≅ dpush (s ≫ Limits.pullback.snd f g) :=
  derivedPushforwardCompIso s.toLRSHom.toShHom (Limits.pullback.snd f g).toLRSHom.toShHom ≪≫
    eqToIso (dpush_comp_eq s (Limits.pullback.snd f g))

/-! ### The projection formula at a closed immersion into the product -/

/-- For a closed immersion `s : Z ⟶ X ×_S Y`, the map `Rs_*𝒪_Z ⊗^𝐋 A ⟶ Rs_*(𝒪_Z ⊗^𝐋 Ls^*A)` of the
projection formula is an isomorphism for every `A`. -/
theorem isIso_projectionFormulaMap_of_isClosedImmersion [IsClosedImmersion s]
    (A : DerivedCategory (Limits.pullback f g).Modules) :
    IsIso (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap
      s.toLRSHom.toShHom (derivedUnitObject Z) A) :=
  DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_of_isClosedEmbedding
    s.toLRSHom.toShHom (IsClosedImmersion.isClosedEmbedding s) (derivedUnitObject Z) A

/-- The projection formula for a closed immersion `s`, as an isomorphism of functors
`Rs_*𝒪_Z ⊗^𝐋 - ≅ Ls^* ⋙ (𝒪_Z ⊗^𝐋 -) ⋙ Rs_*`. -/
def dprojectionClosedImmersionIso [IsClosedImmersion s] :
    dtenLeft (Limits.pullback f g) ((dpush s).obj (derivedUnitObject Z)) ≅
      dpull s ⋙ dtenLeft Z (derivedUnitObject Z) ⋙ dpush s :=
  haveI : ∀ A, IsIso ((dprojectionFormulaRight s (derivedUnitObject Z)).app A) :=
    isIso_projectionFormulaMap_of_isClosedImmersion f g s
  letI inst : IsIso (dprojectionFormulaRight s (derivedUnitObject Z)) := NatIso.isIso_of_isIso_app _
  @asIso _ _ _ _ (dprojectionFormulaRight s (derivedUnitObject Z)) inst

/-- `- ⊗^𝐋 Rs_*𝒪_Z ≅ Ls^* ⋙ Rs_*` for a closed immersion `s`. -/
def dtenDerivedPushforwardUnitIso [IsClosedImmersion s] :
    dtenR (Limits.pullback f g) ((dpush s).obj (derivedUnitObject Z)) ≅ dpull s ⋙ dpush s :=
  dtenRSwapIso (Limits.pullback f g) ((dpush s).obj (derivedUnitObject Z)) ≪≫
    dprojectionClosedImmersionIso f g s ≪≫
    Functor.isoWhiskerLeft (dpull s)
      (Functor.isoWhiskerRight (dtenLeftUnitIso Z) (dpush s) ≪≫ (dpush s).leftUnitor)

/-! ### The Fourier-Mukai functor of the kernel `Rs_*𝒪_Z` -/

/-- For a closed immersion `s : Z ⟶ X ×_S Y`, the Fourier-Mukai functor of the kernel `Rs_*𝒪_Z` is
`L(pr₁ ∘ s)^* ⋙ R(pr₂ ∘ s)_*`. -/
def fourierMukaiDerivedPushforwardUnitIso [IsClosedImmersion s] :
    fourierMukai f g ((dpush s).obj (derivedUnitObject Z)) ≅
      dpull (s ≫ Limits.pullback.fst f g) ⋙ dpush (s ≫ Limits.pullback.snd f g) :=
  Functor.isoWhiskerLeft (dpull (Limits.pullback.fst f g))
      (Functor.isoWhiskerRight (dtenDerivedPushforwardUnitIso f g s)
        (dpush (Limits.pullback.snd f g))) ≪≫
    Functor.isoWhiskerRight (dpullCompFstIso f g s)
      (dpush s ⋙ dpush (Limits.pullback.snd f g)) ≪≫
    Functor.isoWhiskerLeft (dpull (s ≫ Limits.pullback.fst f g)) (dpushCompSndIso f g s)

end Product

/-! ### A kernel pushed forward from a section of the second projection -/

section SectionOfSecondProjection

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (s : Y ⟶ Limits.pullback f g)

/-- For a closed immersion `s` that is a section of `pr₂`, the Fourier-Mukai functor of the kernel
`Rs_*𝒪_Y` is `L(pr₁ ∘ s)^*`. -/
def fourierMukaiIsoDerivedPullbackOfIsSection [IsClosedImmersion s]
    (hsnd : s ≫ Limits.pullback.snd f g = 𝟙 Y) :
    fourierMukai f g ((dpush s).obj (derivedUnitObject Y)) ≅
      dpull (s ≫ Limits.pullback.fst f g) :=
  fourierMukaiDerivedPushforwardUnitIso f g s ≪≫
    Functor.isoWhiskerLeft (dpull (s ≫ Limits.pullback.fst f g))
      (eqToIso (congrArg dpush hsnd) ≪≫ dpushIdIso Y) ≪≫
    (dpull (s ≫ Limits.pullback.fst f g)).rightUnitor

/-- For `f` separated and a section `s` of `pr₂`, the Fourier-Mukai functor of the kernel `Rs_*𝒪_Y`
is `L(pr₁ ∘ s)^*`. -/
def fourierMukaiIsoDerivedPullbackOfCompSndEqId [IsSeparated f]
    (hsnd : s ≫ Limits.pullback.snd f g = 𝟙 Y) :
    fourierMukai f g ((dpush s).obj (derivedUnitObject Y)) ≅
      dpull (s ≫ Limits.pullback.fst f g) :=
  letI : IsClosedImmersion s :=
    DCAG.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section
      (Limits.pullback.snd f g) s hsnd
  fourierMukaiIsoDerivedPullbackOfIsSection f g s hsnd

end SectionOfSecondProjection

end AlgebraicGeometry
