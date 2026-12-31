/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePullbackSupportEquality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubsetBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportGeometricStalkCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.LocalProperties.EtaleLocalList
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.LocalProperties.CohenMacaulay
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MoreOnMorphisms.Fibres
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSupport
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The support of a pullback

Let `g : X' ⟶ X` be a morphism of algebraic spaces and `F` a quasi-coherent `𝒪_X`-module of finite
type. The support of `g^*F` is the preimage of the support of `F` (Stacks 07TZ). The stalks of `F`
at geometric points are finite modules.

## References

* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry.Space

/-! ### Extension of scalars and nonzero modules -/

/-- Let `R → T` be a local homomorphism of local rings and `M` a finite `R`-module. If `M` is not
zero, then neither is its extension of scalars to `T`. -/
@[ega "0 1.7.5" "Nakayama step"]
theorem nontrivial_extendScalars_of_isLocalHom {R T : Type v} [CommRing R] [CommRing T]
    (φ : R →+* T) (M : ModuleCat.{v} R) [IsLocalRing R] [IsLocalRing T] [IsLocalHom φ]
    [Module.Finite R M] [Nontrivial M] :
    Nontrivial ((ModuleCat.extendScalars φ).obj M) := by
  let : Algebra R T := φ.toAlgebra
  have : IsLocalHom (algebraMap R T) := by
    rw [RingHom.algebraMap_toAlgebra]
    infer_instance
  exact (TensorProduct.comm R M T).toEquiv.nontrivial_congr.1
    (DCAG.Support.nontrivial_tensorProduct_of_isLocalHom (R := R) (S := T) (M := M))

/-- A module whose extension of scalars is not zero is not zero. -/
theorem nontrivial_of_nontrivial_extendScalars {R T : Type v} [CommRing R] [CommRing T]
    (φ : R →+* T) (M : ModuleCat.{v} R)
    (h : Nontrivial ((ModuleCat.extendScalars φ).obj M)) : Nontrivial M := by
  let : Algebra R T := φ.toAlgebra
  exact DCAG.Support.nontrivial_of_nontrivial_tensorProduct
    ((TensorProduct.comm R M T).toEquiv.nontrivial_congr.2 h)

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Generators and restriction to affine charts -/

/-- Let `V ⟶ U` be a morphism of affine étale charts and `F` a module that is cartesian on affine
charts. The restrictions to `V` of generators of `F(U)` generate `F(V)`. -/
theorem span_range_chartRestrictLinear_of_span_eq_top {X : AlgebraicSpaces B S hS}
    (F : Modules.{u, u} B S hS X.1 X.2) (hcart : IsCartesianOnAffineCharts F)
    {U V : SmallEtale B S hS X.1} (f : V ⟶ U) (hU : IsAffine (chartScheme U))
    (hV : IsAffine (chartScheme V)) {n : ℕ} (s : Fin n → F.val.obj (op U))
    (hs : Submodule.span (chartRing B S hS X.1 X.2 U) (Set.range s) = ⊤) :
    Submodule.span (chartRing B S hS X.1 X.2 V)
      (Set.range fun i ↦ chartRestrictLinear F f (s i)) = ⊤ := by
  let _ := chartAlgebra (hF := X.2) f
  let _ := chartSectionsModule F f
  have := chartSections_isScalarTower F f
  set T := Submodule.span (chartRing B S hS X.1 X.2 V)
    (Set.range fun i ↦ chartRestrictLinear F f (s i))
  have hmem (x : F.val.obj (op U)) : chartRestrictLinear F f x ∈ T := by
    have hx : x ∈ Submodule.span (chartRing B S hS X.1 X.2 U) (Set.range s) := by
      rw [hs]; exact Submodule.mem_top
    have hfx := Submodule.apply_mem_span_image_of_mem_span (chartRestrictLinear F f) hx
    rw [← Set.range_comp'] at hfx
    exact Submodule.span_le_restrictScalars (chartRing B S hS X.1 X.2 U) _ _ hfx
  refine top_unique ?_
  rw [← (surjective_sectionsBaseChange_iff F f).1 (hcart U V hU hV f).2]
  exact Submodule.span_le.2 (Set.range_subset_iff.2 hmem)

/-! ### The stalk at a geometric point -/

/-- Generators of the sections of `F` over an affine étale neighbourhood of a geometric point
generate the stalk of `F` at the geometric point, if `F` is cartesian on affine charts. -/
private theorem span_range_geometricModuleStalkGerm_eq_top (X : AlgebraicSpaces B S hS)
    (F : Modules.{u, u} B S hS X.1 X.2) (hcart : IsCartesianOnAffineCharts F)
    (x : GeometricPoint B S hS X.1) (N : SmallEtaleNeighborhood x)
    (hN : IsAffine (chartScheme N.chart)) {n : ℕ} (s : Fin n → F.val.obj (op N.chart))
    (hs : Submodule.span (chartRing B S hS X.1 X.2 N.chart) (Set.range s) = ⊤) :
    Submodule.span (etaleLocalRing B S hS X.1 x)
      (Set.range fun i ↦ geometricModuleStalkGerm B S hS X x F N (s i)) = ⊤ := by
  have hcofil := isCofiltered_smallEtaleNeighborhood B S hS X.1 X.2 x
  refine top_unique fun z _ ↦ ?_
  obtain ⟨M, t, rfl⟩ := geometricModuleStalkGerm_jointly_surjective B S hS X x F z
  obtain ⟨P, p₁, p₂, -⟩ := IsCofilteredOrEmpty.cone_objs M N
  obtain ⟨Q, q, hQ⟩ := exists_smallEtaleNeighborhoodHom_isAffine B S hS X x P
  have ht : chartRestrictLinear F (q ≫ p₁).hom t ∈
      Submodule.span (chartRing B S hS X.1 X.2 Q.chart)
        (Set.range fun i ↦ chartRestrictLinear F (q ≫ p₂).hom (s i)) := by
    rw [span_range_chartRestrictLinear_of_span_eq_top B S hS F hcart (q ≫ p₂).hom hN hQ s hs]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ht
  have hgerm : geometricModuleStalkGerm B S hS X x F Q
        (chartRestrictLinear F (q ≫ p₁).hom t) =
      geometricModuleStalkGerm B S hS X x F M t :=
    geometricModuleStalkGerm_map B S hS X x F (q ≫ p₁) t
  rw [← hgerm, ← hc, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [geometricModuleStalkGerm_smul, chartRestrictLinear_apply,
    geometricModuleStalkGerm_map B S hS X x F (q ≫ p₂) (s i)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The stalk of a quasi-coherent module of finite type at a geometric point is a finite module over
the étale local ring. -/
theorem module_finite_geometricModuleStalk (X : AlgebraicSpaces B S hS)
    (F : Modules.{u, u} B S hS X.1 X.2) (hqc : F.IsQuasicoherentOnSite)
    (hft : SheafOfModules.IsFiniteTypeOnSite F) (x : GeometricPoint B S hS X.1) :
    Module.Finite (etaleLocalRing B S hS X.1 x) (geometricModuleStalk B S hS X x F) := by
  have hcofil := isCofiltered_smallEtaleNeighborhood B S hS X.1 X.2 x
  obtain ⟨N⟩ := (IsCofiltered.nonempty : Nonempty (SmallEtaleNeighborhood x))
  obtain ⟨N₀, -, hN₀⟩ := exists_smallEtaleNeighborhoodHom_isAffine B S hS X x N
  have : Module.Finite (chartRing B S hS X.1 X.2 N₀.chart) (F.val.obj (op N₀.chart)) :=
    module_finite_sections_of_isFiniteTypeOnSite F hqc hft N₀.chart hN₀
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin
    (R := chartRing B S hS X.1 X.2 N₀.chart) (M := F.val.obj (op N₀.chart))
  refine ⟨?_⟩
  rw [← span_range_geometricModuleStalkGerm_eq_top B S hS X F
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.1 X.2 F hqc) x N₀ hN₀ s hs]
  exact Submodule.fg_span (Set.finite_range _)

/-! ### The support of a pullback -/

variable {X' X : AlgebraicSpaces B S hS}

/-- Let `g : X' ⟶ X` be a morphism of algebraic spaces and `F` a quasi-coherent `𝒪_X`-module of
finite type. The support of `g^*F` is the preimage of the support of `F`. -/
@[stacks 07TZ "part (3)"]
theorem supportOfSheaf_modulePullback_eq (g : X' ⟶ X) (F : Modules.{u, u} B S hS X.1 X.2)
    (hqc : F.IsQuasicoherentOnSite) (hft : SheafOfModules.IsFiniteTypeOnSite F) :
    supportOfSheaf B S hS X'.1
        ((SheafOfModules.toSheaf _).obj ((modulePullback B S hS g).obj F)) =
      pointsMap B S hS X'.1 g.hom ⁻¹'
        supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F) := by
  ext pt
  rw [Set.mem_preimage, mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X' _ pt,
    mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X F _]
  have hiso := fun ybar ↦ (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
    (geometricModuleStalkPullbackIso B S hS g ybar F).hom)).nontrivial_congr
  constructor
  · rintro ⟨ybar, rfl, hnt⟩
    exact ⟨geometricPointMap g.hom ybar, geometricPointMap_image g.hom ybar,
      nontrivial_of_nontrivial_extendScalars (etaleLocalRingMap X'.2 g.hom ybar) _
        ((hiso ybar).1 hnt)⟩
  · rintro ⟨xbar, hxb, hntx⟩
    obtain ⟨ybar, rfl⟩ := exists_geometricRepresentative B S hS X'.1 pt
    have : IsLocalRing (etaleLocalRing B S hS X'.1 ybar) :=
      isLocalRing_etaleLocalRing B S hS X'.1 X'.2 ybar
    have : IsLocalRing (etaleLocalRing B S hS X.1 (geometricPointMap g.hom ybar)) :=
      isLocalRing_etaleLocalRing B S hS X.1 X.2 (geometricPointMap g.hom ybar)
    have : IsLocalHom (etaleLocalRingMap X'.2 g.hom ybar) :=
      isLocalHom_etaleLocalRingMap B S hS X'.2 X.2 g.hom ybar
    have : Module.Finite (etaleLocalRing B S hS X.1 (geometricPointMap g.hom ybar))
        (geometricModuleStalk B S hS X (geometricPointMap g.hom ybar) F) :=
      module_finite_geometricModuleStalk B S hS X F hqc hft (geometricPointMap g.hom ybar)
    have : Nontrivial (geometricModuleStalk B S hS X (geometricPointMap g.hom ybar) F) :=
      (mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk_of_liesOver B S hS X F
        (geometricPointMap g.hom ybar) _ (geometricPointMap_image g.hom ybar)).1
        ((mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X F _).2
          ⟨xbar, hxb, hntx⟩)
    exact ⟨ybar, rfl, (hiso ybar).2
      (nontrivial_extendScalars_of_isLocalHom (etaleLocalRingMap X'.2 g.hom ybar) _)⟩

end AlgebraicGeometry.Space

end
