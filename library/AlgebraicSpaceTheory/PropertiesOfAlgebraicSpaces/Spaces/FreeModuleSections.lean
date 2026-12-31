/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FreeModuleSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteAffineRefinement
public import Preliminaries.ModulesOnSites.Sites.QuasiCompact.ModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian

/-!
# Sections of a free module over a quasi-compact object

Let `R` be a sheaf of rings on a site.  The free module on a set `I` is the sheafification of the
direct sum of copies of `R`.  Over a quasi-compact object `W` of the site its sections are the
finitely supported families of sections of `R`.  This applies to the affine étale charts of an
algebraic space.

## Main definitions

* `DCAG.Sites.freeSectionsMap`: the map from finitely supported families of sections of `R` to the
  sections of the free module.

## Main results

* `DCAG.Sites.bijective_freeSectionsMap`: it is bijective over a quasi-compact object.
* `AlgebraicGeometry.Space.isQuasiCompactObject_of_isAffine`: an affine étale chart is a
  quasi-compact object of the small étale site.
* `AlgebraicGeometry.Space.bijective_freeSectionsMap_of_isAffine`: the map is bijective over an
  affine étale chart.

## References

* [Stacks Project, Tag 0935](https://stacks.math.columbia.edu/tag/0935)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

universe v' u' u

namespace DCAG.Sites

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The linear map from the finitely supported families `I →₀ R(X)` to the sections over `X` of the
free module on `I`. -/
noncomputable def freeSectionsMap (I : Type u) (X : Cᵒᵖ) :
    ModuleCat.of (R.obj.obj X) (I →₀ (R.obj.obj X)) ⟶ (free (R := R) I).val.obj X :=
  ModuleCat.ofHom (Finsupp.lsum ℕ (fun i ↦ ((ιFree (R := R) i).val.app X).hom))

/-- The map `freeSectionsMap` sends `Finsupp.single i x` to the image of `x` under the `i`-th
inclusion. -/
theorem freeSectionsMap_single (I : Type u) (X : Cᵒᵖ) (i : I) (x : R.obj.obj X) :
    (freeSectionsMap (R := R) I X).hom (Finsupp.single i x) =
      ((ιFree (R := R) i).val.app X).hom x :=
  Finsupp.lsum_single ℕ _ i x

/-- Let `G` be a coproduct of copies of an abelian group `A`. A homomorphism from `I →₀ A` to `G`
which is the `i`-th inclusion on the `i`-th summand is bijective. -/
private theorem bijective_of_isColimit_cofan {I : Type u} {A G : AddCommGrpCat.{u}}
    (j : I → (A ⟶ G)) (h : IsColimit (Cofan.mk G j)) (φ : (I →₀ A) →+ G)
    (hφ : ∀ i x, φ (Finsupp.single i x) = j i x) : Function.Bijective φ := by
  let ψ : G ⟶ AddCommGrpCat.of (I →₀ A) :=
    Cofan.IsColimit.desc h fun i ↦ AddCommGrpCat.ofHom (Finsupp.singleAddHom i)
  have hψ (i : I) (x : A) : ψ (j i x) = Finsupp.single i x :=
    ConcreteCategory.congr_hom (Cofan.IsColimit.fac h _ i) x
  have h₁ : ψ ≫ AddCommGrpCat.ofHom φ = 𝟙 G := Cofan.IsColimit.hom_ext h _ _ fun i ↦ by
    ext x
    exact (congrArg φ (hψ i x)).trans (hφ i x)
  have h₂ : ψ.hom.comp φ = AddMonoidHom.id (I →₀ A) := Finsupp.addHom_ext fun i x ↦
    (congrArg ψ (hφ i x)).trans (hψ i x)
  exact Function.bijective_iff_has_inverse.mpr
    ⟨ψ, DFunLike.congr_fun h₂, ConcreteCategory.congr_hom h₁⟩

/-- The sections of a free module over a quasi-compact object are the finitely supported families of
sections of `R`. -/
theorem bijective_freeSectionsMap (I : Type u) (W : C) (hW : J.IsQuasiCompactObject W) :
    Function.Bijective (freeSectionsMap (R := R) I (op W)).hom := by
  have := sheafOfModules_sections_preserves_coproducts J R W hW I
  let G := SheafOfModules.toSheaf.{u} R ⋙ (sheafSections J AddCommGrpCat.{u}).obj (op W)
  exact bijective_of_isColimit_cofan (fun i ↦ G.map (ιFree (R := R) i))
    (Cofan.isColimitMapCoconeEquiv G _ (freeCofan (R := R) I)
      (isColimitOfPreserves G (isColimitFreeCofan (R := R) I)))
    (freeSectionsMap (R := R) I (op W)).hom.toAddMonoidHom
    fun i x ↦ freeSectionsMap_single I (op W) i x

end DCAG.Sites

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- Presheaves of abelian groups on the small étale ringed site have sheafifications. -/
instance smallEtaleRingedSite_hasWeakSheafify_addCommGrpCat :
    HasWeakSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{u} := by
  change HasWeakSheafify (SmallEtale.topology B S hS F) AddCommGrpCat.{u}
  infer_instance

/-- An affine étale chart is a quasi-compact object of the small étale site. -/
theorem isQuasiCompactObject_of_isAffine (W : SmallEtale B S hS F)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    (SmallEtale.topology B S hS F).IsQuasiCompactObject W := by
  classical
  intro 𝒰 h𝒰
  obtain ⟨ι, hι, V, f, -, hle, hcov⟩ :=
    SmallEtale.exists_finite_affine_refinement B S hS F W hW 𝒰.sieve₀ h𝒰
  let E₀ : PreZeroHypercover.{0} W := ⟨ι, V, f⟩
  let 𝒱 : PreZeroHypercover.{u + 1} W :=
    E₀.restrictIndex (Equiv.ulift.{u + 1, 0} (α := ι))
  have hsieve : 𝒱.sieve₀ = Sieve.ofArrows V f :=
    congrArg Sieve.generate (E₀.presieve₀_restrictIndex_equiv (Equiv.ulift.{u + 1, 0} (α := ι)))
  choose s α hα using fun i : 𝒱.I₀ ↦
    (Sieve.mem_ofArrows_iff _ _ _).1 (hle _ (Sieve.ofArrows_mk V f i.down))
  refine ⟨𝒱, ⟨s, α, fun i ↦ (hα i).symm⟩, ?_, ?_⟩
  · rwa [hsieve]
  · have : Finite 𝒱.I₀ := inferInstanceAs (Finite (ULift.{u + 1} ι))
    exact Set.toFinite _

/-- The sections of a free `𝒪_F`-module over an affine étale chart are the finitely supported
families of functions on the chart. -/
theorem bijective_freeSectionsMap_of_isAffine (I : Type u)
    (W : (smallEtaleRingedSite B S hS F hF).C)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    Function.Bijective (DCAG.Sites.freeSectionsMap
      (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
      I (op W)).hom :=
  DCAG.Sites.bijective_freeSectionsMap I W (isQuasiCompactObject_of_isAffine B S hS F W hW)

end AlgebraicGeometry.Space

end
