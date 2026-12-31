/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/AffineFromSurjectiveUniversallyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.AlgebraStalk
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import SchemeTheory.LimitsOfSchemes.AffineFromFiniteSurjective
public import SchemeTheory.MorphismsOfSchemes.Proper.SeparatedDescent
public import SchemeTheory.MorphismsOfSchemes.RelativeSpec.FilteredLimit
public import SchemeTheory.PropertiesOfSchemes.FiniteAlgebraLimitPresentation.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteSubalgebra.SmallSystem

/-!
# Affineness of the target of a surjective universally closed morphism

A scheme that receives a surjective universally closed morphism from an affine scheme is affine.

## Main results

* `DCAG.AffineFromUniversallyClosed.isIntegralHom_of_isAffine_surjective_universallyClosed`: such a
  morphism is integral.
* `DCAG.AffineFromUniversallyClosed.isAffine_of_surjective_universallyClosed`: its target is affine.

## References

* [Stacks Project, Tag 05YU](https://stacks.math.columbia.edu/tag/05YU)
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.AffineFromUniversallyClosed

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-! ### Affineness and integrality of the morphism -/

/-- A morphism from an affine scheme to a separated scheme is an affine morphism. -/
theorem isAffineHom_of_isAffine_of_isSeparated [IsAffine X] [S.IsSeparated] :
    IsAffineHom f := by
  have h : IsAffineHom (f ≫ terminal.from S) := by
    rw [terminal.comp_from]
    infer_instance
  exact IsAffineHom.of_comp f (terminal.from S)

/-- A scheme receiving a surjective universally closed morphism from an affine scheme is
separated. -/
@[sga "3 V 7.4" "special case"]
theorem isSeparated_of_isAffine_surjective_universallyClosed [IsAffine X] [Surjective f]
    [UniversallyClosed f] : S.IsSeparated :=
  Scheme.isSeparated_of_surjective_universallyClosed f

/-- A scheme receiving a surjective morphism from an affine scheme is quasi-compact. -/
theorem compactSpace_of_isAffine_surjective [IsAffine X] [Surjective f] : CompactSpace S := by
  refine isCompact_univ_iff.mp ?_
  rw [← f.surjective.range_eq]
  exact isCompact_range f.continuous

/-- A surjective universally closed morphism out of an affine scheme is an affine morphism. -/
theorem isAffineHom_of_isAffine_surjective_universallyClosed [IsAffine X] [Surjective f]
    [UniversallyClosed f] : IsAffineHom f := by
  have : S.IsSeparated := isSeparated_of_isAffine_surjective_universallyClosed f
  exact isAffineHom_of_isAffine_of_isSeparated f

/-- A surjective universally closed morphism out of an affine scheme is integral. -/
theorem isIntegralHom_of_isAffine_surjective_universallyClosed [IsAffine X] [Surjective f]
    [UniversallyClosed f] : IsIntegralHom f := by
  have : IsAffineHom f := isAffineHom_of_isAffine_surjective_universallyClosed f
  exact IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩

/-! ### The limit argument -/

/-- If `f : X ⟶ S` is surjective with `X` affine and `S` quasi-compact and quasi-separated, and `X`
is the limit of a directed inverse system of schemes finite over `S` through which `f` factors, then
`S` is affine. -/
private theorem isAffine_of_isLimit_of_isFinite {J : Type u} [Preorder J] [Nonempty J]
    [IsDirected J (· ≤ ·)] (D : Jᵒᵖ ⥤ Scheme.{u}) (st : D ⟶ (Functor.const Jᵒᵖ).obj S)
    (π : (Functor.const Jᵒᵖ).obj X ⟶ D) (hfin : ∀ i, IsFinite (st.app i))
    (hcompat : ∀ i, π.app i ≫ st.app i = f) (hlim : IsLimit (Cone.mk X π)) [IsAffine X]
    [Surjective f] [CompactSpace S] [QuasiSeparatedSpace S] : IsAffine S := by
  have : ∀ {i j : Jᵒᵖ} (g : i ⟶ j), IsAffineHom (D.map g) := by
    intro i j g
    have : IsFinite (st.app j) := hfin j
    have hnat : D.map g ≫ st.app j = st.app i := by simp
    have : IsAffineHom (D.map g ≫ st.app j) := hnat ▸ (hfin i).toIsAffineHom
    exact IsAffineHom.of_comp (D.map g) (st.app j)
  have : ∀ i : Jᵒᵖ, CompactSpace (D.obj i) := by
    intro i
    have := hfin i
    have : CompactSpace (((Functor.const Jᵒᵖ).obj S).obj i) := by dsimp; infer_instance
    exact QuasiCompact.compactSpace_of_compactSpace (st.app i)
  have : ∀ i : Jᵒᵖ, QuasiSeparatedSpace (D.obj i) := by
    intro i
    have := hfin i
    have : QuasiSeparatedSpace (((Functor.const Jᵒᵖ).obj S).obj i) := by dsimp; infer_instance
    exact quasiSeparatedSpace_of_quasiSeparated (st.app i)
  have : IsAffine (Cone.mk X π).pt := ‹IsAffine X›
  obtain ⟨i, hi⟩ := Scheme.exists_isAffine_of_isLimit D (Cone.mk X π) hlim
  have : Surjective (st.app i) := by
    have : Surjective (π.app i ≫ st.app i) := by rw [hcompat i]; infer_instance
    exact Surjective.of_comp (π.app i) (st.app i)
  have := hfin i
  have : IsAffine (D.obj i) := hi
  exact AffineFromFiniteSurjective.isAffine_of_finite_surjective (st.app i)

/-! ### Affineness of the target -/

/-- A scheme admitting a surjective universally closed morphism from an affine scheme is affine. -/
@[stacks 05YU]
theorem isAffine_of_surjective_universallyClosed [IsAffine X] [Surjective f]
    [UniversallyClosed f] : IsAffine S := by
  have : S.IsSeparated := isSeparated_of_isAffine_surjective_universallyClosed f
  have : CompactSpace S := compactSpace_of_isAffine_surjective f
  have hint : IsIntegralHom f := isIntegralHom_of_isAffine_surjective_universallyClosed f
  have haff : IsAffineHom f := isAffineHom_of_isAffine_surjective_universallyClosed f
  have hA : (AffineAlgebraEquivalence.pushforwardAlgebra f).IsIntegral :=
    fun U hU ↦ ((isIntegralHom_iff f).mp hint).2 U hU
  obtain ⟨I, hIp, hIne, hIdir, F, t, ht, hFprop⟩ :=
    AlgebraicGeometry.FiniteSubalgebras.exists_small_isColimit_finite
      (AffineAlgebraEquivalence.pushforwardAlgebra f)
      (AffineAlgebraEquivalence.isQuasicoherent_pushforwardAlgebra f) hA
  obtain ⟨D, st, π, hlim, hcompat, htrans, hstaff, hiso⟩ :=
    RelativeSpec.exists_isLimit_of_isColimit_pushforwardAlgebra f F t ht fun i ↦ (hFprop i).1
  have hstfin : ∀ i, IsFinite (st.app i) := by
    intro i
    have := hstaff i
    refine (FiniteAlgebraLimitPresentation.pushforwardAlgebra_isFinite_iff (st.app i)).mp ?_
    obtain ⟨e⟩ := hiso i
    exact FiniteAlgebraLimitPresentation.isFinite_of_iso e (hFprop i.unop).2
  exact isAffine_of_isLimit_of_isFinite f D st π hstfin hcompat hlim

end DCAG.AffineFromUniversallyClosed
