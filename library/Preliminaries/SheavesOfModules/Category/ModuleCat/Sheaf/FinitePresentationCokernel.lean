/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FinitePresentationCokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.Basic
import Preliminaries.ModulesOnSites.Sheaf.GlobalTypesUnderComparison
import Preliminaries.ModulesOnSites.Sheaf.DirectImage
import Preliminaries.ModulesOnSites.RingedSite
import Preliminaries.ModulesOnSites.Presheaf.PullbackUnivLE
import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.Categories.Functor.Bifunctor
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.NNRat.Floor
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.CategoryTheory.Subterminal
import Mathlib.CategoryTheory.Sites.CartesianMonoidal
import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
import Preliminaries.ModulesOnSites.Sheaf.PresentationUnderFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre

/-!
# Cokernels of modules of finite presentation

## Main results

* `DCAG.SheafOfModules.isFinitePresentation_cokernel`: the cokernel of a morphism from a module of
  finite type into one of finite presentation is of finite presentation.

## References

* [Stacks Project, Tag 0H96](https://stacks.math.columbia.edu/tag/0H96)
* [Stacks Project, Tag 01BP](https://stacks.math.columbia.edu/tag/01BP)
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

universe u v₁ u₁

namespace DCAG.SheafOfModules

variable {X : Type u} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The projection of the kernel of `A ⨿ B ⟶ F` to `B` has composition zero with `B ⟶ F/A`. -/
private theorem kernel_projection_comp_eq_zero {C : Type u₁} [Category.{v₁} C] [Abelian C]
    {A B F Q : C} (f : A ⟶ F) (e : B ⟶ F) (α : Q ≅ A ⨿ B) :
    (kernel.ι (α.hom ≫ coprod.desc f e) ≫ α.hom ≫ coprod.desc 0 (𝟙 B)) ≫ e ≫ cokernel.π f = 0 := by
  have hc : coprod.desc 0 (𝟙 B) ≫ e ≫ cokernel.π f = coprod.desc f e ≫ cokernel.π f := by
    apply coprod.hom_ext <;> simp
  rw [Category.assoc, Category.assoc, hc, ← Category.assoc α.hom, ← Category.assoc (kernel.ι _),
    kernel.condition, zero_comp]

/-- For an epimorphism `B ⟶ F`, the cokernel of the kernel of `A ⨿ B ⟶ F` in `B` is that of
`A ⟶ F`. -/
private noncomputable def cokernelKernelProjectionIso {C : Type u₁} [Category.{v₁} C] [Abelian C]
    {A B F Q : C} (f : A ⟶ F) (e : B ⟶ F) [Epi e] (α : Q ≅ A ⨿ B) :
    cokernel (kernel.ι (α.hom ≫ coprod.desc f e) ≫ α.hom ≫ coprod.desc 0 (𝟙 B)) ≅ cokernel f := by
  have : Epi (coprod.desc f e) := epi_of_epi_fac (coprod.inr_desc f e)
  have : Epi (α.hom ≫ coprod.desc f e) := epi_comp _ _
  have : Epi (e ≫ cokernel.π f) := epi_comp _ _
  refine (cokernelIsCokernel _).coconePointUniqueUpToIso
    (CokernelCofork.IsColimit.ofπ' _ (kernel_projection_comp_eq_zero f e α) fun {T} t ht ↦ ?_)
  have hpr : (coprod.desc 0 t : A ⨿ B ⟶ T) = coprod.desc 0 (𝟙 B) ≫ t := by
    apply coprod.hom_ext <;> simp
  have hh : kernel.ι (α.hom ≫ coprod.desc f e) ≫ α.hom ≫ coprod.desc 0 t = 0 := by
    rw [hpr]
    simpa only [Category.assoc] using ht
  have hw := Abelian.comp_epiDesc _ _ hh
  have hfw : f ≫ Abelian.epiDesc _ _ hh = 0 := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, coprod.inl_desc_assoc,
      coprod.inl_desc] using coprod.inl ≫= α.inv ≫= hw
  have hew : e ≫ Abelian.epiDesc _ _ hh = t := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, coprod.inr_desc_assoc,
      coprod.inr_desc] using coprod.inr ≫= α.inv ≫= hw
  exact ⟨cokernel.desc f _ hfw, by simp [hew]⟩

private theorem isFinitePresentation_cokernel_free_of_generators
    {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {K : SheafOfModules.{u} R} (σ : K.GeneratingSections) [σ.IsFiniteType]
    {I : Type u} [Finite I] (p : K ⟶ SheafOfModules.free I) :
    (cokernel p).IsFinitePresentation := by
  let f : SheafOfModules.free σ.I ⟶ SheafOfModules.free I := σ.π ≫ p
  let g : SheafOfModules.free I ⟶ cokernel p := cokernel.π p
  have H : f ≫ g = 0 := by simp [f, g]
  have H' : IsColimit (CokernelCofork.ofπ g H) := by
    apply isCokernelEpiComp (c := CokernelCofork.ofπ (cokernel.π p) (cokernel.condition p))
      (cokernelIsCokernel p) σ.π
    rfl
  let P := SheafOfModules.presentationOfIsCokernelFree f g H H'
  have : P.IsFinite := ⟨⟨inferInstanceAs (Finite I)⟩, ⟨inferInstanceAs (Finite σ.I)⟩⟩
  exact SliceFinite.isFinitePresentation_of_presentation P

private theorem isFinitePresentation_cokernel_finiteType_to_free
    {C : Type u} [Category.{u} C] [HasBinaryProducts C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X Y, HasSheafify ((J.over X).over Y) AddCommGrpCat.{u}]
    [∀ X Y, ((J.over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {K : SheafOfModules.{u} R} [K.IsFiniteType]
    {I : Type u} [Finite I] (p : K ⟶ SheafOfModules.free I) :
    (cokernel p).IsFinitePresentation := by
  classical
  obtain ⟨q, _⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData K
  refine (isFinitePresentation_iff_exists_cover_isFinitePresentation (cokernel p)).2
    ⟨_, q.X, q.coversTop, fun i ↦ ?_⟩
  let T := SheafOfModules.pushforward (𝟙 (R.over (q.X i)))
  let e : SheafOfModules.free I (R := R.over (q.X i)) ≅
      T.obj (SheafOfModules.free I (R := R)) :=
    SheafOfModules.mapFreeIso T I (Iso.refl _)
  let p' : T.obj K ⟶ SheafOfModules.free I (R := R.over (q.X i)) :=
    T.map p ≫ e.inv
  have : (q.generators i).IsFiniteType :=
    SheafOfModules.LocalGeneratorsData.IsFiniteType.isFiniteType i
  have : (cokernel p').IsFinitePresentation :=
    isFinitePresentation_cokernel_free_of_generators (q.generators i) p'
  let z : (cokernel p).over (q.X i) ≅ cokernel p' :=
    (PreservesCokernel.iso T p).trans <|
      cokernel.mapIso (T.map p) p' (Iso.refl _) e.symm (by simp [p'])
  exact (SheafOfModules.isFinitePresentation (R.over (q.X i))).prop_of_iso z.symm inferInstance

/-- The cokernel of a morphism from a finite free module to a module with a finite presentation is
of finite presentation. -/
private theorem isFinitePresentation_cokernel_free_of_presentation
    {C : Type u} [Category.{u} C] [HasPullbacks C] [HasBinaryProducts C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X Y, HasSheafify ((J.over X).over Y) AddCommGrpCat.{u}]
    [∀ X Y, ((J.over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F : SheafOfModules.{u} R} (P : F.Presentation) [P.IsFinite] [F.IsFinitePresentation]
    [∀ (V : C) (Z : Over V), PreservesColimitsOfSize.{u, u}
      (SheafOfModules.overFunctor.{u} (R.over V) Z)]
    {I : Type u} [Finite I] (f : SheafOfModules.free I ⟶ F) :
    (cokernel f).IsFinitePresentation := by
  let e : SheafOfModules.free P.generators.I ⟶ F := P.generators.π
  let α : SheafOfModules.free (R := R) (I ⊕ P.generators.I) ≅
      SheafOfModules.free (R := R) I ⨿
        SheafOfModules.free (R := R) P.generators.I :=
    (SheafOfModules.freeSumIso (R := R) I P.generators.I).symm
  let θ := α.hom ≫ coprod.desc f e
  have : Epi (coprod.desc f e) := epi_of_epi_fac (coprod.inr_desc f e)
  have : Epi θ := epi_comp α.hom (coprod.desc f e)
  have : (kernel θ).IsFiniteType :=
    LocalKernel.kernel_isFiniteType_of_epi_from_finite_free θ
  let p : kernel θ ⟶ SheafOfModules.free (R := R) P.generators.I :=
    kernel.ι θ ≫ α.hom ≫ coprod.desc 0 (𝟙 _)
  have : (cokernel p).IsFinitePresentation :=
    isFinitePresentation_cokernel_finiteType_to_free (p := p)
  exact (SheafOfModules.isFinitePresentation R).prop_of_iso
    (cokernelKernelProjectionIso f e α) inferInstance

private theorem isFinitePresentation_cokernel_of_presentation
    {C : Type u} [Category.{u} C] [HasPullbacks C] [HasBinaryProducts C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X Y, HasSheafify ((J.over X).over Y) AddCommGrpCat.{u}]
    [∀ X Y, ((J.over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X Y Z, HasSheafify (((J.over X).over Y).over Z) AddCommGrpCat.{u}]
    [∀ X Y Z, (((J.over X).over Y).over Z).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F G : SheafOfModules.{u} R} (P : F.Presentation) [P.IsFinite]
    [G.IsFiniteType] (φ : G ⟶ F) :
    (cokernel φ).IsFinitePresentation := by
  classical
  obtain ⟨q, _⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData G
  refine (isFinitePresentation_iff_exists_cover_isFinitePresentation (cokernel φ)).2
    ⟨_, q.X, q.coversTop, fun i ↦ ?_⟩
  let T := SheafOfModules.pushforward (𝟙 (R.over (q.X i)))
  let P' : (T.obj F).Presentation := P.map T (Iso.refl _)
  have : P'.IsFinite := Presentation.isFinite_map P T (Iso.refl _)
  let _ : HasBinaryProducts (Over (q.X i)) :=
    Over.ConstructProducts.over_binaryProduct_of_pullback
  let _ : ∀ (V : Over (q.X i)) (Z : Over V), PreservesColimitsOfSize.{u, u}
      (SheafOfModules.overFunctor ((R.over (q.X i)).over V) Z) := fun V _ ↦
    let : HasBinaryProducts (Over V) :=
      Over.ConstructProducts.over_binaryProduct_of_pullback
    inferInstance
  have : (T.obj F).IsFinitePresentation :=
    SliceFinite.isFinitePresentation_of_presentation (C := Over (q.X i))
      (Rs := R.over (q.X i)) (M := T.obj F) P'
  let σ := q.generators i
  have : σ.IsFiniteType := SheafOfModules.LocalGeneratorsData.IsFiniteType.isFiniteType i
  let f : SheafOfModules.free σ.I ⟶ T.obj F := σ.π ≫ T.map φ
  have : (cokernel f).IsFinitePresentation :=
    isFinitePresentation_cokernel_free_of_presentation P' f
  let z : cokernel f ≅ T.obj (cokernel φ) :=
    (cokernelEpiComp σ.π (T.map φ)).trans (PreservesCokernel.iso T φ).symm
  exact (SheafOfModules.isFinitePresentation (R.over (q.X i))).prop_of_iso z inferInstance

/-- The cokernel of a morphism from a module of finite type into one of finite presentation is of
finite presentation. -/
@[stacks 0H96, instance]
theorem isFinitePresentation_cokernel {F G : SheafOfModules.{u} R} (φ : G ⟶ F)
    [F.IsFinitePresentation] [G.IsFiniteType] :
    (cokernel φ).IsFinitePresentation := by
  classical
  obtain ⟨q, _⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData F
  refine (isFinitePresentation_iff_exists_cover_isFinitePresentation (cokernel φ)).2
    ⟨_, q.X, q.coversTop, fun i ↦ ?_⟩
  let T := SheafOfModules.pushforward (𝟙 (R.over (q.X i)))
  let φ' : T.obj G ⟶ T.obj F := T.map φ
  have : (T.obj G).IsFiniteType := isFiniteType_over_of_isFiniteType (q.X i)
  have : (cokernel φ').IsFinitePresentation :=
    isFinitePresentation_cokernel_of_presentation (q.presentation i) φ'
  let z : cokernel φ' ≅ T.obj (cokernel φ) := (PreservesCokernel.iso T φ).symm
  exact (SheafOfModules.isFinitePresentation (R.over (q.X i))).prop_of_iso z inferInstance

end DCAG.SheafOfModules

end
