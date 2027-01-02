/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImageFTS/Basic.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.PreservesInterior
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeNoetherian
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology

/-!
# The upper shriek functor of a compactification

Let `S` be a quasi-compact quasi-separated scheme and `f : X ⟶ Y` a morphism of
`AlgebraicGeometry.FTS S`, the category of schemes separated and of finite type over `S`. Let
`j : X ⟶ X̄` be a compactification of `X` over `Y` with structure morphism `f̄ : X̄ ⟶ Y`, and `ā`
the right adjoint of `Rf̄_*` on `D_QCoh` ([Stacks, Tag 0A9E]). The upper shriek functor of `j` is
`f^! = j^* ∘ ā` ([Stacks, Tag 0A9Y]).

## Main definitions

* `DCAG.Duality.schemeShriek`: [Stacks, Tag 0A9Y], the functor `f^! = j^* ∘ ā` of a
  compactification.
* `DCAG.Duality.properCompactification`: a proper morphism is its own compactification.

## Main results

* `DCAG.Duality.instCommShiftSchemeShriek`, `DCAG.Duality.isTriangulated_schemeShriek`: `f^!` is an
  exact functor of triangulated categories.
* `DCAG.Duality.upperShriekProperIso`: for `f` proper and the identity compactification, `f^!` is
  the right adjoint `a` of `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`.
* `DCAG.Duality.twistedInverseImageIdIso`, `DCAG.Duality.quasiCoherentDerivedPullbackIdIso`: along
  the identity, `ā` and `Lj^*` are the identity functor.

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0A9Y](https://stacks.math.columbia.edu/tag/0A9Y)
* [Stacks Project, Tag 0ATU](https://stacks.math.columbia.edu/tag/0ATU)
* [Stacks Project, Tag 0AU0](https://stacks.math.columbia.edu/tag/0AU0)
* [Stacks Project, Tag 0F41](https://stacks.math.columbia.edu/tag/0F41)
* [Stacks Project, Tag 0F42](https://stacks.math.columbia.edu/tag/0F42)
-/

@[expose] public noncomputable section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

/-! ### Derived pullback and derived direct image along the identity -/

section Identity

variable (Y : Scheme.{u})

/-- Degreewise pullback of sheaves of modules along the identity is left exact: it is isomorphic
to the identity functor. -/
theorem preservesFiniteLimits_pullback_id :
    PreservesFiniteLimits (Scheme.Modules.pullback (𝟙 Y)) :=
  preservesFiniteLimits_of_natIso (Scheme.Modules.pullbackId Y).symm

/-- Derived pullback along the identity is the identity. Degreewise pullback along `𝟙_Y` is exact,
so `L(𝟙_Y)^*` is its derived functor degreewise; and degreewise pullback along `𝟙_Y` is the
identity. -/
def derivedPullbackIdIso : derivedPullback (𝟙 Y) ≅ 𝟭 (DerivedCategory Y.Modules) :=
  have := preservesFiniteLimits_pullback_id Y
  have := AlgebraicGeometry.preservesFiniteColimits_modulesPullback (𝟙 Y)
  derivedPullbackMapDerivedIso (𝟙 Y) ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ (Scheme.Modules.pullbackId Y)
      ≪≫
      DCAG.Homology.mapDerivedCategoryIdIso (C₁ := Y.Modules)

/-- Derived direct image along the identity is the identity. `R(𝟙_Y)_*` is a right adjoint of
`L(𝟙_Y)^*`, which is the identity functor, and the identity functor is a right adjoint of itself;
right adjoints are unique up to canonical isomorphism. -/
def derivedPushforwardIdIso : derivedPushforward (𝟙 Y) ≅ 𝟭 (DerivedCategory Y.Modules) :=
  Adjunction.rightAdjointUniq
    ((derivedAdjunction (𝟙 Y)).ofNatIsoLeft (derivedPullbackIdIso Y)) Adjunction.id

/-- Derived pullback along the identity is the identity on `D_QCoh(𝒪_Y)`: the ambient isomorphism
`DCAG.Duality.derivedPullbackIdIso` read on the full subcategory. -/
def quasiCoherentDerivedPullbackIdIso
    (hpull : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPullback (𝟙 Y)).obj K.obj)).IsQuasicoherent) :
    quasiCoherentDerivedPullback (𝟙 Y) hpull ≅ 𝟭 (quasiCoherentDerivedCategory Y) :=
  NatIso.ofComponents
    (fun K ↦ ObjectProperty.isoMk _ ((derivedPullbackIdIso Y).app K.obj))
    fun e ↦ ObjectProperty.hom_ext _ ((derivedPullbackIdIso Y).hom.naturality e.hom)

variable (hpush : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward (𝟙 Y)).obj K.obj)).IsQuasicoherent)

/-- Derived direct image along the identity is the identity on `D_QCoh(𝒪_Y)`: the ambient
isomorphism read on the full subcategory of complexes with quasi-coherent cohomology. -/
def quasiCoherentDerivedPushforwardIdIso :
    quasiCoherentDerivedPushforward (𝟙 Y) hpush ≅ 𝟭 (quasiCoherentDerivedCategory Y) :=
  NatIso.ofComponents
    (fun K ↦ ObjectProperty.isoMk _ ((derivedPushforwardIdIso Y).app K.obj))
    fun e ↦ ObjectProperty.hom_ext _ ((derivedPushforwardIdIso Y).hom.naturality e.hom)

/-- The restriction of `R(𝟙_Y)_*` to `D_QCoh(𝒪_Y)` has a right adjoint, for every scheme `Y`. -/
instance isLeftAdjoint_quasiCoherentDerivedPushforward_id :
    (quasiCoherentDerivedPushforward (𝟙 Y) hpush).IsLeftAdjoint :=
  ⟨⟨𝟭 (quasiCoherentDerivedCategory Y),
    ⟨Adjunction.id.ofNatIsoLeft (quasiCoherentDerivedPushforwardIdIso Y hpush).symm⟩⟩⟩

/-- The twisted inverse image of the identity is the identity functor. -/
def twistedInverseImageIdIso :
    twistedInverseImage (𝟙 Y) hpush ≅ 𝟭 (quasiCoherentDerivedCategory Y) :=
  Adjunction.rightAdjointUniq
    ((twistedInverseImageAdjunction (𝟙 Y) hpush).ofNatIsoLeft
      (quasiCoherentDerivedPushforwardIdIso Y hpush)) Adjunction.id

end Identity

variable {S : Scheme.{u}} {X Y : AlgebraicGeometry.FTS S} (f : X ⟶ Y)
  (j : AlgebraicGeometry.CompactificationOf (Over.mk f.left))

/-- The open immersion of a compactification of `f`, followed by its structure morphism, is `f`. -/
theorem immersion_comp_toBase : j.immersion ≫ j.toBase = f.left := by
  simp [CompactificationOf.immersion, CompactificationOf.toBase]

section UpperShriek

variable [CompactSpace S] [QuasiSeparatedSpace S]

/-- Over a quasi-compact quasi-separated base the open immersion of a compactification is
quasi-compact. -/
instance quasiCompact_immersion : QuasiCompact j.immersion :=
  @quasiCompact_of_compactSpace _ _ j.immersion (inferInstanceAs (CompactSpace X.left)) _

/-- Let `S` be a quasi-compact quasi-separated scheme, `f : X ⟶ Y` a morphism of schemes separated
and of finite type over `S`, and `j` a compactification of `X` over `Y` with proper structure
morphism `f̄ : X̄ ⟶ Y`. The upper shriek functor of `j` is `f^! K = ā(K)|_X`, where `ā` is the right
adjoint of `Rf̄_* : D_QCoh(𝒪_X̄) ⥤ D_QCoh(𝒪_Y)`. -/
@[stacks 0A9Y]
def schemeShriek :
    quasiCoherentDerivedCategory Y.left ⥤ quasiCoherentDerivedCategory X.left :=
  twistedInverseImage j.toBase (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase) ⋙
    quasiCoherentDerivedPullback' j.immersion

/-- The functor `f^!` commutes with the shift. -/
instance instCommShiftSchemeShriek : (schemeShriek f j).CommShift ℤ :=
  let := (twistedInverseImageAdjunction j.toBase
    (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase)).rightAdjointCommShift ℤ
  let := commShiftQuasiCoherentDerivedPullback j.immersion
    (isQuasicoherent_homology_derivedPullback' j.immersion)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs j.immersion)
  inferInstanceAs ((twistedInverseImage j.toBase
    (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase) ⋙
      quasiCoherentDerivedPullback' j.immersion).CommShift ℤ)

/-- The functor `f^!` is an exact functor of triangulated categories. -/
instance isTriangulated_schemeShriek : (schemeShriek f j).IsTriangulated := by
  have hpush := isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase
  have hpull := isQuasicoherent_homology_derivedPullback' j.immersion
  have hpushImm := isQuasicoherent_homology_derivedPushforward_of_qcqs j.immersion
  let := (twistedInverseImageAdjunction j.toBase hpush).rightAdjointCommShift ℤ
  let := (twistedInverseImageAdjunction j.toBase hpush).commShift_of_leftAdjoint ℤ
  have : (twistedInverseImage j.toBase hpush).IsTriangulated :=
    (twistedInverseImageAdjunction j.toBase hpush).isTriangulated_rightAdjoint
  let := commShiftQuasiCoherentDerivedPullback j.immersion hpull hpushImm
  let := (quasiCoherentDerivedAdjunction j.immersion hpull hpushImm).commShift_of_rightAdjoint ℤ
  have : (quasiCoherentDerivedPullback j.immersion hpull).IsTriangulated :=
    (quasiCoherentDerivedAdjunction j.immersion hpull hpushImm).isTriangulated_leftAdjoint
  exact inferInstanceAs ((twistedInverseImage j.toBase hpush ⋙
    quasiCoherentDerivedPullback j.immersion hpull).IsTriangulated)

end UpperShriek

/-! ### A proper morphism is its own compactification -/

/-- A proper morphism of `AlgebraicGeometry.FTS S` is its own compactification: the identity
is an open immersion and the structure morphism is proper. This exhibits an object of
`AlgebraicGeometry.CompactificationOf (Over.mk f.left)`, so the quantification over
compactifications in `DCAG.Duality.schemeShriek` is over a nonempty category for such `f`. -/
def properCompactification [IsProper f.left] :
    AlgebraicGeometry.CompactificationOf (Over.mk f.left) :=
  ⟨StructuredArrow.mk (𝟙 (Over.mk f.left)), ⟨inferInstanceAs (IsOpenImmersion (𝟙 X.left)),
    inferInstanceAs (IsProper f.left)⟩⟩

/-- The ambient scheme of `properCompactification f` is the source `X.left` of `f`. -/
@[simp]
theorem properCompactification_space [IsProper f.left] :
    (properCompactification f).space = X.left :=
  rfl

/-- The proper structure morphism of `properCompactification f` is `f.left`. -/
@[simp]
theorem properCompactification_toBase [IsProper f.left] :
    (properCompactification f).toBase = f.left :=
  rfl

/-- The open immersion of `properCompactification f` is the identity of `X.left`. -/
@[simp]
theorem properCompactification_immersion [IsProper f.left] :
    (properCompactification f).immersion = 𝟙 X.left :=
  rfl

/-! ### The upper shriek of a proper morphism is the right adjoint of `Rf_*` -/

section Proper

variable [CompactSpace S] [QuasiSeparatedSpace S] [IsProper f.left]

/-- For a proper morphism, `f^!` at the identity compactification is the right adjoint `a` of
`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`. With `X̄ = X` the open immersion is `𝟙_X`, and `L(𝟙_X)^*` is the
identity of `D_QCoh(𝒪_X)`. -/
def upperShriekProperIso :
    schemeShriek f (properCompactification f) ≅
      twistedInverseImage f.left (isQuasicoherent_homology_derivedPushforward_of_qcqs f.left) :=
  Functor.isoWhiskerLeft
      (twistedInverseImage f.left (isQuasicoherent_homology_derivedPushforward_of_qcqs f.left))
      (quasiCoherentDerivedPullbackIdIso X.left _) ≪≫ Functor.rightUnitor _

end Proper

end DCAG.Duality
