/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SchemeTheoreticSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleEssentialImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubsetBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteEpi
public import Preliminaries.Tags.StacksAttribute

/-!
# The scheme-theoretic support of a module

Let `F` be a quasi-coherent module of finite type on an algebraic space `X`. The scheme-theoretic
support of `F` is the smallest closed subspace of `X` from which `F` is a direct image. Its ideal is
the annihilator of `F`.

## References

* [Stacks Project, Lemma 67.15.3 (Tag 07U0)](https://stacks.math.columbia.edu/tag/07U0)
* [Stacks Project, Definition 67.15.4 (Tag 07U1)](https://stacks.math.columbia.edu/tag/07U1)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The ideal of the functions on an étale chart `U` that annihilate the sections of `F` over every
étale chart over `U`. -/
def annihilatorIdealAt (F : Modules.{u, u} B S hS X.1 X.2)
    (U : (SmallEtale B S hS X.1)ᵒᵖ) :
    Ideal (ToType
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj
        U)) where
  carrier := {a | ∀ (W : (SmallEtale B S hS X.1)ᵒᵖ) (g : U ⟶ W) (t : F.val.obj W),
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj.map
      g).hom a • t = 0}
  add_mem' {a b} ha hb := by
    intro W g t
    rw [map_add, add_smul, ha W g t, hb W g t, add_zero]
  zero_mem' := by
    intro W g t
    rw [map_zero, zero_smul]
  smul_mem' c a ha := by
    intro W g t
    rw [smul_eq_mul, map_mul, mul_smul, ha W g t, smul_zero]

/-- A function in the annihilator ideal of a chart annihilates the sections of `F` over that chart.
-/
theorem smul_eq_zero_of_mem_annihilatorIdealAt (F : Modules.{u, u} B S hS X.1 X.2)
    (U : (SmallEtale B S hS X.1)ᵒᵖ)
    (a : ToType
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj
        U))
    (ha : a ∈ annihilatorIdealAt B S hS X F U) (t : F.val.obj U) :
    a • t = 0 := by
  have e : ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O).obj.map (𝟙 U)).hom a = a :=
    congrArg (fun φ ↦ RingCat.Hom.hom φ a)
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O).obj.map_id U)
  exact (congrArg (· • t) e).symm.trans (ha U (𝟙 U) t)

/-- The annihilator ideals are stable under restriction. -/
theorem annihilatorIdealAt_map (F : Modules.{u, u} B S hS X.1 X.2)
    {U V : (SmallEtale B S hS X.1)ᵒᵖ} (f : U ⟶ V)
    (a : ToType
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj
        U))
    (ha : a ∈ annihilatorIdealAt B S hS X F U) :
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj.map
      f).hom a ∈ annihilatorIdealAt B S hS X F V := by
  intro W g t
  have e : ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O).obj.map (f ≫ g)).hom a =
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O).obj.map g).hom
        (((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O).obj.map f).hom a) :=
    congrArg (fun φ ↦ RingCat.Hom.hom φ a)
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O).obj.map_comp f g)
  exact (congrArg (· • t) e).symm.trans (ha W (f ≫ g) t)

/-- A function lies in the annihilator ideal if its restrictions to a covering do. -/
theorem mem_annihilatorIdealAt_of_sieve (F : Modules.{u, u} B S hS X.1 X.2)
    (U : (SmallEtale B S hS X.1)ᵒᵖ)
    (s : ToType
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj
        U))
    (T : Sieve U.unop) (hT : T ∈ SmallEtale.topology B S hS X.1 U.unop)
    (h : ∀ (W : (SmallEtale B S hS X.1)ᵒᵖ) (m : U ⟶ W), T m.unop →
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O).obj.map m).hom s ∈
        annihilatorIdealAt B S hS X F W) :
    s ∈ annihilatorIdealAt B S hS X F U := by
  intro W g t
  have hsep : Presheaf.IsSheaf (SmallEtale.topology B S hS X.1) F.val.presheaf := F.isSheaf
  refine hsep.isSeparated W.unop (T.pullback g.unop)
    ((SmallEtale.topology B S hS X.1).pullback_stable g.unop hT) _ 0 ?_
  intro W' g' hg'
  have hzero := smul_eq_zero_of_mem_annihilatorIdealAt B S hS X F (op W') _
    (h (op W') (g ≫ g'.op) hg') (F.val.map g'.op t)
  have hsm : F.val.map g'.op (((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O).obj.map g).hom s • t) = 0 :=
    (F.val.map_smul g'.op _ t).trans hzero
  exact hsm.trans (map_zero _).symm

/-- The *annihilator* of an `𝒪_X`-module `F`, a sheaf of ideals of `𝒪_X`. -/
def annihilatorIdealSheaf (F : Modules.{u, u} B S hS X.1 X.2) :
    (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule where
  obj U := annihilatorIdealAt B S hS X F U
  map f a ha := annihilatorIdealAt_map B S hS X F f a ha
  isSheaf {U} s hs :=
    mem_annihilatorIdealAt_of_sieve B S hS X F U s _ hs fun _ _ hm ↦ hm

/-- The sections of the annihilator over an étale chart are the annihilator ideal of the chart. -/
theorem annihilatorIdealSheaf_obj (F : Modules.{u, u} B S hS X.1 X.2)
    (U : (SmallEtale B S hS X.1)ᵒᵖ) :
    (annihilatorIdealSheaf B S hS X F).obj U = annihilatorIdealAt B S hS X F U :=
  rfl

/-! ### The annihilator ideal on an affine chart -/

/-- Let `V ⟶ U` be a morphism of affine étale charts and `F` a quasi-coherent module. If a function
on `U` annihilates the sections of `F` over `U`, then its restriction annihilates the sections over
`V`. -/
private theorem smul_chartRestrict_eq_zero_of_isAffine (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) {U V : SmallEtale B S hS X.1}
    (hU : IsAffine (chartScheme U)) (hV : IsAffine (chartScheme V)) (g : V ⟶ U)
    (a : chartRing B S hS X.1 X.2 U) (ha : ∀ y : F.val.obj (op U), a • y = 0)
    (t : F.val.obj (op V)) :
    chartRestrict (hF := X.2) g a • t = 0 := by
  have hcart := isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.1 X.2 F hF
    U V hU hV g
  have hspan := (surjective_sectionsBaseChange_iff F g).1 hcart.2
  have hle : Submodule.span (chartRing B S hS X.1 X.2 V)
      (Set.range fun x : F.val.obj (op U) ↦ chartRestrictLinear F g x) ≤
      LinearMap.ker (LinearMap.lsmul (chartRing B S hS X.1 X.2 V) (F.val.obj (op V))
        (chartRestrict (hF := X.2) g a)) := by
    rw [Submodule.span_le]
    rintro y ⟨x, rfl⟩
    have hy := chartRestrictLinear_smul F g a x
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.lsmul_apply]
    rw [← hy, ha x, map_zero]
  rw [hspan] at hle
  exact LinearMap.mem_ker.1 (hle Submodule.mem_top)

/-- Let `F` be a quasi-coherent module. A function on an affine étale chart that annihilates the
sections of `F` over the chart lies in its annihilator ideal. -/
theorem mem_annihilatorIdealAt_of_isAffine (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (U : SmallEtale B S hS X.1)
    (hU : IsAffine (chartScheme U)) (a : chartRing B S hS X.1 X.2 U)
    (ha : ∀ y : F.val.obj (op U), a • y = 0) :
    a ∈ annihilatorIdealAt B S hS X F (op U) := by
  have hcd : (AffineEtale.inclusion B S hS X.1).IsCoverDense
      (SmallEtale.topology B S hS X.1) :=
    (AffineEtale.inclusion_isSpecialCocontinuous B S hS X.1 X.2).2.isCoverDense'
  have hsep : Presheaf.IsSheaf (SmallEtale.topology B S hS X.1) F.val.presheaf := F.isSheaf
  intro W g t
  obtain ⟨W⟩ := W
  refine hsep.isSeparated W _
    ((AffineEtale.inclusion B S hS X.1).is_cover_of_isCoverDense
      (SmallEtale.topology B S hS X.1) W) _ 0 ?_
  rintro Y f ⟨A, l, n, ⟨rfl⟩⟩
  have hinner := smul_chartRestrict_eq_zero_of_isAffine B S hS X F hF hU A.property
    (n ≫ g.unop) a ha (chartRestrictLinear F n t)
  have hcomp : chartRestrict (hF := X.2) (n ≫ g.unop) a =
      chartRestrict (hF := X.2) n (chartRestrict (hF := X.2) g.unop a) :=
    DFunLike.congr_fun (chartRestrict_comp (hF := X.2) g.unop n) a
  have e3 := (congrArg
    (fun r : chartRing B S hS X.1 X.2 ((AffineEtale.inclusion B S hS X.1).obj A) ↦
      r • chartRestrictLinear F n t) hcomp).symm.trans hinner
  have e2 := chartRestrictLinear_smul F n (chartRestrict (hF := X.2) g.unop a) t
  have e1 := chartRestrictLinear_comp F n l
    (((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O).obj.map g).hom a • t)
  exact (e1.trans ((congrArg (chartRestrictLinear F l) (e2.trans e3)).trans
    (map_zero _))).trans (map_zero _).symm

/-- The annihilator ideal of a quasi-coherent module on an affine étale chart is the annihilator of
the module of sections. -/
theorem chartIdeal_annihilatorIdealSheaf_eq_annihilator (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (U : SmallEtale B S hS X.1)
    (hU : IsAffine (chartScheme U)) :
    chartIdeal B S hS X (annihilatorIdealSheaf B S hS X F) U =
      Module.annihilator (chartRing B S hS X.1 X.2 U) (F.val.obj (op U)) :=
  le_antisymm
    (fun a ha ↦ Module.mem_annihilator.2 fun y ↦
      smul_eq_zero_of_mem_annihilatorIdealAt B S hS X F (op U) a ha y)
    (fun a ha ↦ mem_annihilatorIdealAt_of_isAffine B S hS X F hF U hU a
      fun y ↦ Module.mem_annihilator.1 ha y)

/-! ### Quasi-coherence of the annihilator ideal sheaf -/

/-- The annihilator of a quasi-coherent module of finite type is cartesian on affine charts. -/
theorem isCartesianOnAffineCharts_annihilatorIdealSheaf (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite)
    (hft : PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS X.1 X.2).J F.val) :
    IsCartesianOnAffineCharts (annihilatorIdealSheaf B S hS X F).toSheafOfModules := by
  have hcart := isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.1 X.2 F hF
  refine isCartesianOnAffineCharts_submodule_unit_of_surjective B S hS X _
    fun U V hU hV f ↦ surjective_sectionsBaseChange_of_chartIdeal_le_map B S hS X _ f ?_
  let _ := chartAlgebra (hF := X.2) f
  let _ := chartSectionsModule F f
  have _ := chartSections_isScalarTower F f
  have _hflat : Module.Flat (chartRing B S hS X.1 X.2 U) (chartRing B S hS X.1 X.2 V) :=
    moduleFlat_chartRing_of_isAffine f hU hV
  have _hfin : Module.Finite (chartRing B S hS X.1 X.2 U) (F.val.obj (op U)) :=
    moduleFinite_sections_of_isFiniteType B S hS X.1 X.2 hcart hft hU
  have he : Module.annihilator (chartRing B S hS X.1 X.2 V) (F.val.obj (op V)) =
      Module.annihilator (chartRing B S hS X.1 X.2 V)
        (TensorProduct (chartRing B S hS X.1 X.2 U) (chartRing B S hS X.1 X.2 V)
          (F.val.obj (op U))) :=
    (LinearEquiv.annihilator_eq
      (LinearEquiv.ofBijective (sectionsBaseChange F f) (hcart U V hU hV f))).symm
  rw [chartIdeal_annihilatorIdealSheaf_eq_annihilator B S hS X F hF V hV,
    chartIdeal_annihilatorIdealSheaf_eq_annihilator B S hS X F hF U hU, he,
    ← map_annihilator_eq_annihilator_tensor, chartAlgebra_algebraMap]

/-- The annihilator of a quasi-coherent module of finite type is quasi-coherent. -/
theorem isQuasicoherentOnSite_annihilatorIdealSheaf (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite)
    (hft : PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS X.1 X.2).J F.val) :
    (annihilatorIdealSheaf B S hS X F).toSheafOfModules.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isCartesianOnAffineCharts _
    (isCartesianOnAffineCharts_annihilatorIdealSheaf B S hS X F hF hft)

/-! ### The scheme-theoretic support -/

/-- A closed subspace of an algebraic space as an algebraic space. -/
abbrev closedSubspaceToSpace (Z : ClosedSubspaces B S hS X.1) : AlgebraicSpaces B S hS :=
  ⟨Z.1.toFunctor, Z.2.1⟩

/-- The inclusion of a closed subspace as a morphism of algebraic spaces. -/
abbrev closedSubspaceInclusion (Z : ClosedSubspaces B S hS X.1) :
    closedSubspaceToSpace B S hS X Z ⟶ X :=
  ObjectProperty.homMk Z.1.ι

/-- If the ideal of a closed subspace annihilates `F`, then it is contained in the annihilator of
`F`. -/
theorem definingIdealSheaf_le_annihilatorIdealSheaf (F : Modules.{u, u} B S hS X.1 X.2)
    (Z : ClosedSubspaces B S hS X.1)
    (hann : AnnihilatedByKerIdeal B S hS (closedSubspaceInclusion B S hS X Z) F) :
    definingIdealSheaf B S hS X Z ≤ annihilatorIdealSheaf B S hS X F := by
  intro U a ha W g t
  refine hann W _ ((SheafOfModules.mem_kerIdeal _ W _).2 ?_) t
  exact definingIdealAt_map B S hS X Z g a ha

/-- The closed subspaces of `X` whose ideal annihilates `F`. -/
def annihilatingClosedSubspaces (F : Modules.{u, u} B S hS X.1 X.2) : Set (Subfunctor X.1) :=
  {Z | ∃ hZ : IsClosedSubspace B S hS Z,
    definingIdealSheaf B S hS X ⟨Z, hZ⟩ ≤ annihilatorIdealSheaf B S hS X F}

/-- The *scheme-theoretic support* of `F`, the intersection of the closed subspaces of `X` whose
ideal annihilates `F`. -/
@[stacks 07U1]
def schemeTheoreticSupport (F : Modules.{u, u} B S hS X.1 X.2) : Subfunctor X.1 :=
  sInf (annihilatingClosedSubspaces B S hS X F)

/-- The scheme-theoretic support of `F` is the closed subspace whose ideal is the annihilator of
`F`. -/
theorem schemeTheoreticSupport_eq_of_definingIdealSheaf_eq
    (F : Modules.{u, u} B S hS X.1 X.2) (Z : ClosedSubspaces B S hS X.1)
    (hZ : definingIdealSheaf B S hS X Z = annihilatorIdealSheaf B S hS X F) :
    schemeTheoreticSupport B S hS X F = Z.1 := by
  refine le_antisymm (sInf_le ⟨Z.2, le_of_eq hZ⟩) (le_sInf ?_)
  rintro W ⟨hW, hle⟩
  exact le_of_definingIdealSheaf_le B S hS X Z ⟨W, hW⟩ (hZ ▸ hle)

/-- The scheme-theoretic support of a quasi-coherent module `F` of finite type is a closed subspace,
and its ideal is the annihilator of `F`. -/
theorem exists_isClosedSubspace_schemeTheoreticSupport (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite)
    (hft : PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS X.1 X.2).J F.val) :
    ∃ hZ : IsClosedSubspace B S hS (schemeTheoreticSupport B S hS X F),
      definingIdealSheaf B S hS X ⟨schemeTheoreticSupport B S hS X F, hZ⟩ =
        annihilatorIdealSheaf B S hS X F := by
  obtain ⟨Z, hZ⟩ := exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite B S hS X _
    (isQuasicoherentOnSite_annihilatorIdealSheaf B S hS X F hF hft)
  have heq := schemeTheoreticSupport_eq_of_definingIdealSheaf_eq B S hS X F Z hZ
  refine ⟨heq ▸ Z.2, ?_⟩
  have : (⟨schemeTheoreticSupport B S hS X F, heq ▸ Z.2⟩ : ClosedSubspaces B S hS X.1) = Z :=
    Subtype.ext heq
  rw [this, hZ]

/-! ### Modules on the scheme-theoretic support -/

/-- Every quasi-coherent `𝒪_X`-module that the ideal of `Z` annihilates is the direct image along `i
: Z ⟶ X` of a quasi-coherent module. -/
def IsQuasicoherentEssImagePushforward {Z : AlgebraicSpaces B S hS} (i : Z ⟶ X) : Prop :=
  ∀ M : Modules.{u, u} B S hS X.1 X.2, M.IsQuasicoherentOnSite →
    AnnihilatedByKerIdeal B S hS i M →
      ∃ G : Modules.{u, u} B S hS Z.1 Z.2, G.IsQuasicoherentOnSite ∧
        Nonempty ((modulePushforward B S hS i).obj G ≅ M)

/-- Let `i` be a closed immersion. If `i_*G ≅ M`, then `i^*M ≅ G`. -/
private theorem nonempty_modulePullback_iso_of_modulePushforward_iso
    {Z : AlgebraicSpaces B S hS} (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    (M : Modules.{u, u} B S hS X.1 X.2) (G : Modules.{u, u} B S hS Z.1 Z.2)
    (e : (modulePushforward B S hS i).obj G ≅ M) :
    Nonempty ((modulePullback B S hS i).obj M ≅ G) :=
  ⟨((modulePullback B S hS i).mapIso e).symm ≪≫ (modulePullbackCounitIso B S hS i hi).app G⟩

/-- Let `i : Z ⟶ X` be a closed immersion. Every quasi-coherent `𝒪_X`-module that the ideal of `Z`
annihilates is the direct image of a quasi-coherent module on `Z`. -/
theorem isQuasicoherentEssImagePushforward_of_isClosedImmersion {Z : AlgebraicSpaces B S hS}
    (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom) :
    IsQuasicoherentEssImagePushforward B S hS X i := by
  intro M hM hann
  obtain ⟨G, ⟨e⟩⟩ := essImage_modulePushforward_of_annihilatedByKerIdeal B S hS i hi M hann
  refine ⟨G, ?_, ⟨e⟩⟩
  obtain ⟨eG⟩ := nonempty_modulePullback_iso_of_modulePushforward_iso B S hS X i hi M G e
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso eG
    (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS i M hM)

/-- The ideal of the scheme-theoretic support of `F` annihilates `F`. -/
theorem annihilatedByKerIdeal_schemeTheoreticSupport (F : Modules.{u, u} B S hS X.1 X.2)
    (hZ : IsClosedSubspace B S hS (schemeTheoreticSupport B S hS X F))
    (hid : definingIdealSheaf B S hS X ⟨schemeTheoreticSupport B S hS X F, hZ⟩ =
      annihilatorIdealSheaf B S hS X F) :
    AnnihilatedByKerIdeal B S hS
      (closedSubspaceInclusion B S hS X ⟨schemeTheoreticSupport B S hS X F, hZ⟩) F := by
  intro U a ha t
  have hd : definingIdealAt B S hS X ⟨schemeTheoreticSupport B S hS X F, hZ⟩ U =
      annihilatorIdealAt B S hS X F U := by
    rw [← definingIdealSheaf_obj B S hS X, ← annihilatorIdealSheaf_obj B S hS X, hid]
  refine smul_eq_zero_of_mem_annihilatorIdealAt B S hS X F U a ?_ t
  rw [← hd]
  exact (SheafOfModules.mem_kerIdeal _ U a).1 ha

/-- A quasi-coherent module of finite type is the direct image of a quasi-coherent module on its
scheme-theoretic support. -/
@[stacks 07U0 "existence of the quasi-coherent module on the scheme-theoretic support"]
theorem exists_module_on_schemeTheoreticSupport (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite)
    (hft : PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS X.1 X.2).J F.val) :
    ∃ (hZ : IsClosedSubspace B S hS (schemeTheoreticSupport B S hS X F))
      (G : Modules.{u, u} B S hS
        (closedSubspaceToSpace B S hS X ⟨schemeTheoreticSupport B S hS X F, hZ⟩).1
        (closedSubspaceToSpace B S hS X ⟨schemeTheoreticSupport B S hS X F, hZ⟩).2),
      G.IsQuasicoherentOnSite ∧ Nonempty ((modulePushforward B S hS
        (closedSubspaceInclusion B S hS X
          ⟨schemeTheoreticSupport B S hS X F, hZ⟩)).obj G ≅ F) := by
  obtain ⟨hZ, hid⟩ := exists_isClosedSubspace_schemeTheoreticSupport B S hS X F hF hft
  exact ⟨hZ, isQuasicoherentEssImagePushforward_of_isClosedImmersion B S hS X
    (closedSubspaceInclusion B S hS X ⟨schemeTheoreticSupport B S hS X F, hZ⟩) hZ.2
    F hF (annihilatedByKerIdeal_schemeTheoreticSupport B S hS X F hZ hid)⟩

/-- The scheme-theoretic support of `F` is contained in every closed subspace of `X` from which `F`
is a direct image. -/
@[stacks 07U0 "minimality of the scheme-theoretic support"]
theorem schemeTheoreticSupport_le (F : Modules.{u, u} B S hS X.1 X.2)
    (Z : ClosedSubspaces B S hS X.1)
    (G : Modules.{u, u} B S hS (closedSubspaceToSpace B S hS X Z).1
      (closedSubspaceToSpace B S hS X Z).2)
    (e : (modulePushforward B S hS (closedSubspaceInclusion B S hS X Z)).obj G ≅ F) :
    schemeTheoreticSupport B S hS X F ≤ Z.1 :=
  sInf_le ⟨Z.2, definingIdealSheaf_le_annihilatorIdealSheaf B S hS X F Z
    (annihilatedByKerIdeal_of_essImage_modulePushforward B S hS
      (closedSubspaceInclusion B S hS X Z) ⟨G, ⟨e⟩⟩)⟩

/-- A module on a closed subspace is of finite type if its direct image is. -/
@[stacks 07U0 "part (3): the module on the closed subspace is of finite type"]
theorem isFiniteTypeOnSite_module_on_closedSubspace (F : Modules.{u, u} B S hS X.1 X.2)
    (hFft : SheafOfModules.IsFiniteTypeOnSite F) (Z : ClosedSubspaces B S hS X.1)
    (G : Modules.{u, u} B S hS (closedSubspaceToSpace B S hS X Z).1
      (closedSubspaceToSpace B S hS X Z).2)
    (e : (modulePushforward B S hS (closedSubspaceInclusion B S hS X Z)).obj G ≅ F) :
    SheafOfModules.IsFiniteTypeOnSite G := by
  obtain ⟨eG⟩ := nonempty_modulePullback_iso_of_modulePushforward_iso B S hS X
    (closedSubspaceInclusion B S hS X Z) Z.2.2 F G e
  have hpf := isFiniteTypeOnSite_modulePullback B S hS
    (closedSubspaceInclusion B S hS X Z) F hFft
  have _ : Epi eG.hom := CategoryTheory.IsIso.epi_of_iso eG.hom
  exact DCAG.SheafOfModules.isFiniteTypeOnSite_of_epi eG.hom hpf

end AlgebraicGeometry.Space

end
