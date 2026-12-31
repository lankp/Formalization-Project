/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentIrreducibleIdealInjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentFiniteProduct
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitChartDescent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSchemeTheoreticSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HomOverIdealUnitLocus
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealCoproductGenericIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModulePushforwardMono
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPointsInjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQuasicoherentPushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePushforwardQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Perfect.ProperModuleSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforwardExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentGenericFreeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedIdealSheafOfClosedSet
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives

/-!
# A sum of ideals in a coherent module with integral support

Let `ℱ` be a coherent module on a Noetherian algebraic space `X` whose scheme-theoretic support `i :
Z ⟶ X` is reduced with `|Z|` irreducible.  Then there are `r > 0`, a nonzero quasi-coherent sheaf of
ideals `ℐ` on `Z` and an injective morphism `i_*(ℐ^{⊕ r}) ⟶ ℱ` whose cokernel has support in a
proper closed subset of `Z`.

For `Z = X` the module is free over an affine open chart.  By
`AlgebraicGeometry.Space.exists_homRestrict_eq` ([Stacks, Tag 07UM]) the elements of a basis are the
images of `1` under morphisms `ℐⁿ ⟶ ℱ`, where `V(ℐ)` is the complement of the chart.

## Main results

* `exists_mono_biproduct_idealSheaf_cokernel_support_subset`: the case `Z = X`.
* `isCoherent_modulePushforward_quasicoherentIdeal`: `i_*ℐ` is coherent.
* `isNoetherian_closedSubfunctor`: a closed subspace of a Noetherian algebraic space is Noetherian.
* `exists_mono_modulePushforward_idealSum_of_schemeTheoreticSupport`: the general case.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03IE, 04JS, 07UM, 07UQ
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Sections over the affine charts -/

section Affine

variable (X : AlgebraicSpaces B S hS)

/-- A section of a sheaf of modules that is zero on every affine chart above its chart is zero. -/
theorem eq_zero_of_forall_affine_map_eq_zero {P : Modules.{u, u} B S hS X.1 X.2}
    {W : SmallEtale B S hS X.1} (s : P.val.obj (op W))
    (h : ∀ A : SmallEtale B S hS X.1, IsAffine (chartScheme A) → ∀ g : A ⟶ W,
      P.val.map g.op s = 0) : s = 0 := by
  refine (Presheaf.IsSheaf.isSeparated P.isSheaf) W _
    ((SmallEtale.isCoverDense_affineEtaleInclusion B S hS X.1 X.2).is_cover W) s 0 ?_
  rintro Y f ⟨⟨A, lift, map, fac⟩⟩
  rw [← fac]
  have e := congrArg (fun φ ↦ (ConcreteCategory.hom φ) s)
    (P.val.presheaf.map_comp map.op lift.op)
  refine (e.trans ?_).trans (map_zero _).symm
  change P.val.presheaf.map lift.op (P.val.map map.op s) = 0
  rw [h ((AffineEtale.inclusion B S hS X.1).obj A) A.property map]
  exact (P.val.presheaf.map lift.op).hom.map_zero

/-- Let `X` be reduced with irreducible space of points, and `J` a sheaf of ideals with nonempty
unit locus.  A morphism `K ⟶ 𝒪_X` that is zero over every affine chart on which `J` is the unit
ideal is zero. -/
theorem eq_zero_of_val_app_eq_zero_on_affine_idealUnitCharts
    (hred : HasEtaleLocalProperty B S hS X.1 (fun Y : Scheme.{u} ↦ IsReduced Y))
    (hirr : IrreducibleSpace (points B S hS X.1))
    (J : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hJ : (idealUnitLocus B S hS X J).Nonempty)
    {K : Modules.{u, u} B S hS X.1 X.2}
    (θ : K ⟶ spaceStructureSheafModule B S hS X)
    (hθ : ∀ W : SmallEtale B S hS X.1, IsAffine (chartScheme W) → J.obj (op W) = ⊤ →
      ∀ x : K.val.obj (op W), θ.val.app (op W) x = 0) :
    θ = 0 := by
  refine eq_zero_of_val_app_eq_zero_on_idealUnitCharts B S hS X hred hirr J hJ θ
    fun W hW x ↦ eq_zero_of_forall_affine_map_eq_zero B S hS X _ fun A hA g ↦ ?_
  exact (PresheafOfModules.naturality_apply θ.val g.op x).symm.trans
    (hθ A hA (SheafOfModules.Submodule.unit_obj_eq_top_of_map J g.op hW) _)

/-- If `φ` is surjective on the sections over every affine chart on which `J` is the unit ideal,
then its cokernel has support in the zero locus of `J`. -/
theorem supportOfSheaf_cokernel_subset_idealZeroLocus_of_surjective_affine
    (J : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    {P F : Modules.{u, u} B S hS X.1 X.2} (φ : P ⟶ F)
    (hsurj : ∀ W : SmallEtale B S hS X.1, IsAffine (chartScheme W) → J.obj (op W) = ⊤ →
      ∀ s : F.val.obj (op W), ∃ y : P.val.obj (op W), φ.val.app (op W) y = s) :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj
        (cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ)) ⊆
      idealZeroLocus B S hS X J := by
  refine supportOfSheaf_subset_idealZeroLocus_of_forall_subsingleton B S hS X _ J ?_
  intro V hV W g
  have hπ : ∀ (Y : SmallEtale B S hS X.1) (y : P.val.obj (op Y)),
      (cokernel.π (C := Modules.{u, u} B S hS X.1 X.2) φ).val.app (op Y)
        (φ.val.app (op Y) y) = 0 := fun Y y ↦
    congrArg (fun k : P ⟶ cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ => k.val.app (op Y) y)
      (cokernel.condition (C := Modules.{u, u} B S hS X.1 X.2) φ)
  have hzero : ∀ t : (cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ).val.obj (op W),
      t = 0 := by
    intro t
    refine eq_zero_of_forall_affine_map_eq_zero B S hS X t fun A hA a ↦ ?_
    obtain ⟨Sv, hSv, hcov⟩ := DCAG.SheafOfModules.EpiMono.exists_covering_of_epi
      (cokernel.π (C := Modules.{u, u} B S hS X.1 X.2) φ)
      ((cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ).val.map a.op t)
    refine (Presheaf.IsSheaf.isSeparated
      (cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ).isSheaf) A Sv hSv _ 0 ?_
    intro Y f hf
    obtain ⟨b, hb⟩ := hcov f hf
    refine hb.symm.trans (Eq.trans ?_ (map_zero _).symm)
    refine eq_zero_of_forall_affine_map_eq_zero B S hS X _ fun A' hA' a' ↦ ?_
    have hA'top : J.obj (op A') = ⊤ :=
      SheafOfModules.Submodule.unit_obj_eq_top_of_map J (a' ≫ f ≫ a ≫ g).op hV
    obtain ⟨y, hy⟩ := hsurj A' hA' hA'top (F.val.map a'.op b)
    refine (PresheafOfModules.naturality_apply
      (cokernel.π (C := Modules.{u, u} B S hS X.1 X.2) φ).val a'.op b).symm.trans ?_
    exact (congrArg (fun z ↦ (cokernel.π (C := Modules.{u, u} B S hS X.1 X.2) φ).val.app
      (op A') z) hy.symm).trans (hπ A' y)
  exact ⟨fun a b ↦ by rw [hzero a, hzero b]⟩

/-- A finite sum of morphisms of modules, on a section. -/
theorem sum_val_app_apply {L G : Modules.{u, u} B S hS X.1 X.2} {ι : Type*}
    (s : Finset ι)
    (f : ι → (L ⟶ G)) (W : (SmallEtale B S hS X.1)ᵒᵖ) (x : L.val.obj W) :
    (∑ i ∈ s, f i).val.app W x = ∑ i ∈ s, (f i).val.app W x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).val.app W x + ·) ih

/-- Let `X` be reduced with irreducible space of points and `I` a sheaf of ideals with nonempty unit
locus.  A morphism from a finite direct sum of copies of a sheaf of ideals that is injective over
the affine charts on which `I` is the unit ideal is a monomorphism. -/
theorem mono_biproduct_desc_of_injective_on_affine_idealUnitCharts
    (hred : HasEtaleLocalProperty B S hS X.1 (fun Y : Scheme.{u} ↦ IsReduced Y))
    (hirr : IrreducibleSpace (points B S hS X.1))
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hI : (idealUnitLocus B S hS X I).Nonempty) {r : ℕ}
    (J : (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O))).Submodule)
    {G : Modules.{u, u} B S hS X.1 X.2}
    (Φ : Fin r → (J.toSheafOfModules ⟶ G))
    (hinj : ∀ W : SmallEtale B S hS X.1, IsAffine (chartScheme W) → I.obj (op W) = ⊤ →
      ∀ y : Fin r → J.toSheafOfModules.val.obj (op W),
        ∑ k, (Φ k).val.app (op W) (y k) = 0 → ∀ k, y k = 0) :
    Mono (biproduct.desc Φ) := by
  have _ : Mono J.ι := SheafOfModules.Submodule.instMonoι J
  refine Preadditive.mono_of_cancel_zero _ ?_
  intro L ψ hψ
  let π : ∀ k : Fin r, (⨁ fun _ : Fin r ↦ J.toSheafOfModules) ⟶ J.toSheafOfModules :=
    fun k ↦ biproduct.π _ k
  have hdec : ψ ≫ biproduct.desc Φ = ∑ k, (ψ ≫ π k) ≫ Φ k := by
    rw [biproduct.desc_eq, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (Category.assoc _ _ _).symm
  have hcoord : ∀ k, ψ ≫ π k ≫ J.ι = 0 := by
    intro k
    refine eq_zero_of_val_app_eq_zero_on_affine_idealUnitCharts B S hS X hred hirr I hI _
      fun W hW hWtop x ↦ ?_
    have h0 := congrArg (fun m ↦ m.val.app (op W) x) (hdec.symm.trans hψ)
    have h1 : ∑ k, (Φ k).val.app (op W) ((ψ ≫ π k).val.app (op W) x) = 0 :=
      (sum_val_app_apply B S hS X Finset.univ _ (op W) x).symm.trans h0
    have h2 := hinj W hW hWtop _ h1 k
    change (J.ι.val.app (op W) ((ψ ≫ π k).val.app (op W) x)) = 0
    rw [h2, map_zero]
  refine biproduct.hom_ext _ _ fun k ↦ ?_
  rw [zero_comp]
  refine (cancel_mono J.ι).1 ?_
  rw [zero_comp, Category.assoc]
  exact hcoord k

end Affine

/-! ### Charts lying in an open immersion chart, and in the complement of an ideal -/

section Charts

variable {B S hS} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- There is at most one morphism from a chart to a chart that is an open immersion. -/
theorem hom_ext_of_isOpenImmersion {C W : SmallEtale B S hS F}
    (hC : IsOpenImmersion B S hS C.1.hom) (f g : W ⟶ C) : f = g := by
  have _ : Mono C.1.hom := mono_of_presheaf_isOpenImmersion hC
  have h : yoneda.map f.hom.left = yoneda.map g.hom.left :=
    (cancel_mono C.1.hom).1 ((CostructuredArrow.w f.hom).trans (CostructuredArrow.w g.hom).symm)
  exact ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (yoneda.map_injective h))

/-- A chart whose image lies in that of an open immersion chart maps to it. -/
theorem nonempty_hom_of_range_subset {C W : SmallEtale B S hS F}
    (hC : IsOpenImmersion B S hS C.1.hom)
    (h : Set.range (pointsMap B S hS (yoneda.obj W.obj.left) W.1.hom) ⊆
      Set.range (pointsMap B S hS (yoneda.obj C.obj.left) C.1.hom)) : Nonempty (W ⟶ C) := by
  obtain ⟨σ, hσ⟩ := exists_hom_of_range_pointsMap_subset C hC W.1.hom h
  exact ⟨ObjectProperty.homMk (CostructuredArrow.homMk σ hσ)⟩

/-- If a chart maps to another chart, then its image lies in that of the other. -/
theorem range_subset_of_hom {C W : SmallEtale B S hS F} (g : W ⟶ C) :
    Set.range (pointsMap B S hS (yoneda.obj W.obj.left) W.1.hom) ⊆
      Set.range (pointsMap B S hS (yoneda.obj C.obj.left) C.1.hom) := by
  rintro _ ⟨w, rfl⟩
  refine ⟨pointsMap B S hS _ (yoneda.map g.hom.left) w, ?_⟩
  rw [← pointsMap_comp_apply B S hS (yoneda.map g.hom.left) C.1.hom w, CostructuredArrow.w g.hom]

variable (B S hS)

/-- A chart of `X` whose image lies in the unit locus of `ℐ` is a chart of `U = X ∖ V(ℐ)`. -/
theorem exists_pc_eq_of_range_subset_idealUnitLocus (X : AlgebraicSpaces B S hS)
    (I : IdealSheaves B S hS X.1 X.2) (W : SmallEtale B S hS X.1)
    (hW : Set.range (pointsMap B S hS (yoneda.obj W.obj.left) W.1.hom) ⊆
      idealUnitLocus B S hS X I) :
    ∃ P : SmallEtale B S hS (idealComplement B S hS X I).1, pc B S hS X I P = W := by
  obtain ⟨g, hg⟩ := (factorsThrough_openSubspace_iff_points B S hS X.2
    (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _)
    (idealComplementSubfunctor B S hS X I)
    (isOpenSubspace_idealComplementSubfunctor B S hS X I) W.1.hom).2
      (hW.trans (range_pointsMap_idealComplementι B S hS X I).ge)
  refine ⟨⟨CostructuredArrow.mk g, ?_⟩, ?_⟩
  · exact presheaf_etale_of_postcomp B S hS (presheaf_etale_idealComplementι B S hS X I)
      W.property hg
  · exact ObjectProperty.FullSubcategory.ext
      (congrArg (fun α : yoneda.obj W.obj.left ⟶ X.1 ↦
        (CostructuredArrow.mk α : CostructuredArrow yoneda X.1)) hg)

/-- The image of a chart of `U = X ∖ V(ℐ)` lies in the unit locus of `ℐ`. -/
theorem range_pc_subset_idealUnitLocus (X : AlgebraicSpaces B S hS)
    (I : IdealSheaves B S hS X.1 X.2) (P : SmallEtale B S hS (idealComplement B S hS X I).1) :
    Set.range (pointsMap B S hS (yoneda.obj (pc B S hS X I P).obj.left) (pc B S hS X I P).1.hom) ⊆
      idealUnitLocus B S hS X I := by
  rintro _ ⟨w, rfl⟩
  rw [← range_pointsMap_idealComplementι B S hS X I]
  exact ⟨_, (pointsMap_comp_apply B S hS P.1.hom (idealComplementι B S hS X I).hom w).symm⟩

/-- The image of a chart on which `I` is the unit ideal lies in the unit locus of `I`. -/
theorem range_subset_idealUnitLocus_of_eq_top (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (W : SmallEtale B S hS X.1) (hW : I.obj (op W) = ⊤) :
    Set.range (pointsMap B S hS (yoneda.obj W.obj.left) W.1.hom) ⊆
      idealUnitLocus B S hS X I := by
  rintro _ ⟨w, rfl⟩
  exact ⟨W, hW, w, rfl⟩

end Charts

/-! ### Extending a section over the open complement through a power of the ideal -/

section Extension

variable (Y : AlgebraicSpaces B S hS) (I : IdealSheaves B S hS Y.1 Y.2)
  {C : SmallEtale B S hS Y.1} (hC : IsOpenImmersion B S hS C.1.hom)
  (hIC : idealUnitLocus B S hS Y I ⊆
    Set.range (pointsMap B S hS (yoneda.obj C.obj.left) C.1.hom))

include hC hIC

/-- A section of `G` over an open immersion chart `C` that contains the unit locus of `ℐ` gives a
global section of the restriction of `G` to `U = X ∖ V(ℐ)`. -/
theorem exists_sections_restrictToIdealComplement (G : Modules.{u, u} B S hS Y.1 Y.2)
    (s : G.val.obj (op C)) :
    ∃ σ : ((restrictToIdealComplement B S hS Y I).obj G).sections,
      ∀ (P : SmallEtale B S hS (idealComplement B S hS Y I).1) (f : pc B S hS Y I P ⟶ C),
        σ.1 (op P) = G.val.map f.op s := by
  have hlift : ∀ P : SmallEtale B S hS (idealComplement B S hS Y I).1,
      Nonempty (pc B S hS Y I P ⟶ C) := fun P ↦
    nonempty_hom_of_range_subset hC ((range_pc_subset_idealUnitLocus B S hS Y I P).trans hIC)
  refine ⟨⟨fun P ↦ G.val.map (hlift P.unop).some.op s, ?_⟩, fun P f ↦ ?_⟩
  · intro P P' f
    have e := congrArg (fun φ ↦ (ConcreteCategory.hom φ) s)
      (G.val.presheaf.map_comp (hlift P.unop).some.op
        ((smallEtalePostcomp B S hS (idealComplementι B S hS Y I)
          (isEtale_idealComplementι B S hS Y I)).map f.unop).op)
    refine e.symm.trans ?_
    exact congrArg (fun g : pc B S hS Y I P'.unop ⟶ C ↦
      (ConcreteCategory.hom (G.val.presheaf.map g.op)) s) (hom_ext_of_isOpenImmersion hC _ _)
  · rw [hom_ext_of_isOpenImmersion hC f (hlift P).some]

omit hIC in
/-- Let `C` be an open immersion chart of a Noetherian algebraic space whose image is the unit locus
of a quasi-coherent sheaf of ideals `ℐ`.  For every section `s` over `C` of a coherent module `G`
there are `n` and a morphism `ℐⁿ ⟶ G` that carries `1` to `s` over every chart above `C`. -/
theorem exists_idealPowModule_hom_val_app_one
    (hIC : idealUnitLocus B S hS Y I =
      Set.range (pointsMap B S hS (yoneda.obj C.obj.left) C.1.hom))
    (hIc : IsCartesianOnAffineCharts I.toSheafOfModules)
    (hN : IsNoetherian B S hS Y.1) (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (hG : IsCoherent B S hS Y.1 Y.2 G)
    (s : G.val.obj (op C)) :
    ∃ (n : ℕ) (Ψ : idealPowModule I n (SheafOfModules.unit
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))) ⟶ G),
      ∀ (W : SmallEtale B S hS Y.1) (g : W ⟶ C)
        (h1 : SheafOfModules.unitOf
            (1 : ((DCAG.SheafOfModules.Tensor.ringSheaf
              (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj.obj (op W)) ∈
          (idealPowSubmodule I n (SheafOfModules.unit
            ((DCAG.SheafOfModules.Tensor.ringSheaf
              (smallEtaleRingedSite B S hS Y.1 Y.2).O)))).obj (op W)),
        Ψ.val.app (op W) ⟨_, h1⟩ = G.val.map g.op s := by
  have : Fact (HasEtaleLocalProperty B S hS Y.1
    (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨hN.2.2⟩
  obtain ⟨σ, hσ⟩ := exists_sections_restrictToIdealComplement B S hS Y I hC hIC.le G s
  let θ : (restrictToIdealComplement B S hS Y I).obj (SheafOfModules.unit
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))) ⟶
      (restrictToIdealComplement B S hS Y I).obj G :=
    ((restrictToIdealComplement B S hS Y I).obj G).unitHomEquiv.symm σ
  obtain ⟨n, Ψ, hΨ⟩ := exists_homRestrict_eq B S hS Y I hIc _ G θ hN hIq
    hG.toIsQuasicoherentOnSite (isCoherent_structureSheaf B S hS Y.1 Y.2)
  refine ⟨n, Ψ, fun W g h1 ↦ ?_⟩
  have hW : Set.range (pointsMap B S hS (yoneda.obj W.obj.left) W.1.hom) ⊆
      idealUnitLocus B S hS Y I := (range_subset_of_hom g).trans hIC.ge
  obtain ⟨P, rfl⟩ := exists_pc_eq_of_range_subset_idealUnitLocus B S hS Y I W hW
  have h2 : (restrictToIdealComplement B S hS Y I).map Ψ =
      (idealPowRestrictIso B S hS Y I n _).hom ≫ θ := (Iso.inv_comp_eq _).1 hΨ
  have h3 := congrArg (fun m ↦ m.val.app (op P) ⟨_, h1⟩) h2
  refine h3.trans ?_
  change θ.val.app (op P)
    (1 : ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS (idealComplement B S hS Y I).1
        (idealComplement B S hS Y I).2).O)).obj.obj (op P)) = _
  refine (SheafOfModules.unitHomEquiv_apply_coe _ θ (op P)).symm.trans ?_
  exact (congrArg (fun z : ((restrictToIdealComplement B S hS Y I).obj G).sections ↦
    z.1 (op P)) (Equiv.apply_symm_apply _ σ)).trans (hσ P g)

end Extension

/-! ### The case `Z = X` -/

section Integral

variable (Y : AlgebraicSpaces B S hS)

/-- Let the morphisms `Φ k : J ⟶ G` be multiplication by the elements of a basis of `G` over `C`.
Then their sum is injective over the affine charts on which `I` is the unit ideal. -/
theorem forall_eq_zero_of_sum_val_app_eq_zero_of_val_app_eq_smul
    {C : SmallEtale B S hS Y.1} (hCaff : IsAffine (chartScheme C))
    {G : Modules.{u, u} B S hS Y.1 Y.2} (hGcart : IsCartesianOnAffineCharts G)
    {n : ℕ} (b : Module.Basis (Fin n) (chartRing B S hS Y.1 Y.2 C) (G.val.obj (op C)))
    (I : IdealSheaves B S hS Y.1 Y.2)
    (J : (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))).Submodule)
    (Φ : Fin n → (J.toSheafOfModules ⟶ G))
    (hmapC : ∀ W : SmallEtale B S hS Y.1, I.obj (op W) = ⊤ → Nonempty (W ⟶ C))
    (hval : ∀ (k : Fin n) (W : SmallEtale B S hS Y.1) (g : W ⟶ C)
      (a : chartRing B S hS Y.1 Y.2 W) (ha : SheafOfModules.unitOf a ∈ J.obj (op W)),
      (Φ k).val.app (op W) ⟨_, ha⟩ = a • chartRestrictLinear G g (b k)) :
    ∀ W : SmallEtale B S hS Y.1, IsAffine (chartScheme W) → I.obj (op W) = ⊤ →
      ∀ y : Fin n → J.toSheafOfModules.val.obj (op W),
        ∑ k, (Φ k).val.app (op W) (y k) = 0 → ∀ k, y k = 0 := by
  intro W hW hWtop y hy k
  obtain ⟨g⟩ := hmapC W hWtop
  obtain ⟨b', hb'⟩ := exists_basis_restrict G hGcart hCaff hW g b
  have hsum : ∑ k, (show chartRing B S hS Y.1 Y.2 W from (y k).1) • b' k = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hy
    rw [hb' k]
    exact (hval k W g _ (y k).2).symm
  exact Subtype.ext (Fintype.linearIndependent_iff.mp b'.linearIndependent _ hsum k)

/-- Let the morphisms `Φ k : J ⟶ G` be multiplication by the elements of a basis of `G` over `C`.
Then their sum is surjective over the affine charts on which `I` is the unit ideal. -/
theorem exists_biproduct_desc_val_app_eq_of_val_app_eq_smul
    {C : SmallEtale B S hS Y.1} (hCaff : IsAffine (chartScheme C))
    {G : Modules.{u, u} B S hS Y.1 Y.2} (hGcart : IsCartesianOnAffineCharts G)
    {n : ℕ} (b : Module.Basis (Fin n) (chartRing B S hS Y.1 Y.2 C) (G.val.obj (op C)))
    (I : IdealSheaves B S hS Y.1 Y.2)
    (J : (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))).Submodule)
    (Φ : Fin n → (J.toSheafOfModules ⟶ G))
    (hmapC : ∀ W : SmallEtale B S hS Y.1, I.obj (op W) = ⊤ → Nonempty (W ⟶ C))
    (hmem : ∀ W : SmallEtale B S hS Y.1, (W ⟶ C) → ∀ a : chartRing B S hS Y.1 Y.2 W,
      SheafOfModules.unitOf a ∈ J.obj (op W))
    (hval : ∀ (k : Fin n) (W : SmallEtale B S hS Y.1) (g : W ⟶ C)
      (a : chartRing B S hS Y.1 Y.2 W) (ha : SheafOfModules.unitOf a ∈ J.obj (op W)),
      (Φ k).val.app (op W) ⟨_, ha⟩ = a • chartRestrictLinear G g (b k)) :
    ∀ W : SmallEtale B S hS Y.1, IsAffine (chartScheme W) → I.obj (op W) = ⊤ →
      ∀ t : G.val.obj (op W), ∃ z, (biproduct.desc Φ).val.app (op W) z = t := by
  intro W hW hWtop t
  obtain ⟨g⟩ := hmapC W hWtop
  obtain ⟨b', hb'⟩ := exists_basis_restrict G hGcart hCaff hW g b
  refine ⟨(∑ k : Fin n,
    ((biproduct.ι (fun _ : Fin n ↦ J.toSheafOfModules) k).val.app (op W)).hom
      ⟨b'.repr t k, hmem W g (b'.repr t k)⟩ :
        (biproduct (fun _ : Fin n ↦ J.toSheafOfModules)).val.obj (op W)), ?_⟩
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) (b'.sum_repr t)
  have e1 := congrArg (fun m ↦ m.val.app (op W) ⟨_, hmem W g (b'.repr t k)⟩)
    (biproduct.ι_desc Φ k)
  exact e1.trans ((hval k W g _ (hmem W g (b'.repr t k))).trans
    (congrArg (b'.repr t k • ·) (hb' k).symm))

/-- The image of a chart that is an open immersion is the unit locus of a quasi-coherent sheaf of
ideals. -/
private theorem exists_idealUnitLocus_eq_range {C : SmallEtale B S hS Y.1}
    (hC : IsOpenImmersion B S hS C.1.hom) :
    ∃ I : IdealSheaves B S hS Y.1 Y.2, I.toSheafOfModules.IsQuasicoherentOnSite ∧
      idealUnitLocus B S hS Y I =
        Set.range (pointsMap B S hS (yoneda.obj C.obj.left) C.1.hom) := by
  have hT := (isOpen_range_pointsMap_of_isOpenImmersion B S hS C.1.hom hC).isClosed_compl
  exact ⟨reducedIdealSheaf B S hS Y _ hT, isQuasicoherentOnSite_reducedIdealSheaf B S hS Y _ hT,
    compl_injective (idealZeroLocus_reducedIdealSheaf B S hS Y _ hT)⟩

/-- Let `C` be a chart that is an open immersion, with image the unit locus of a quasi-coherent
sheaf of ideals `ℐ`, and `b k` finitely many sections over `C` of a coherent module `G`.  Then there
are a quasi-coherent sheaf of ideals `𝒥` that is the unit ideal over the charts above `C`, and
morphisms `𝒥 ⟶ G` that over these charts are multiplication by the `b k`. -/
private theorem exists_idealSheaf_hom_val_app_eq_smul {C : SmallEtale B S hS Y.1}
    (hC : IsOpenImmersion B S hS C.1.hom) (I : IdealSheaves B S hS Y.1 Y.2)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hIC : idealUnitLocus B S hS Y I =
      Set.range (pointsMap B S hS (yoneda.obj C.obj.left) C.1.hom))
    (hN : IsNoetherian B S hS Y.1) (G : Modules.{u, u} B S hS Y.1 Y.2)
    (hG : IsCoherent B S hS Y.1 Y.2 G) {n : ℕ} (b : Fin n → G.val.obj (op C)) :
    ∃ (J : (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))).Submodule)
      (Φ : Fin n → (J.toSheafOfModules ⟶ G)), J.toSheafOfModules.IsQuasicoherentOnSite ∧
      (∀ W : SmallEtale B S hS Y.1, (W ⟶ C) → J.obj (op W) = ⊤) ∧
      ∀ (k : Fin n) (W : SmallEtale B S hS Y.1) (g : W ⟶ C)
        (a : chartRing B S hS Y.1 Y.2 W) (ha : SheafOfModules.unitOf a ∈ J.obj (op W)),
        (Φ k).val.app (op W) ⟨_, ha⟩ = a • chartRestrictLinear G g (b k) := by
  have : Fact (HasEtaleLocalProperty B S hS Y.1
    (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨hN.2.2⟩
  choose m Ψ hΨ using fun k ↦ exists_idealPowModule_hom_val_app_one B S hS Y I hC hIC
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS Y.1 Y.2 _ hIq) hN hIq G hG (b k)
  let N := Finset.univ.sup m
  let J := idealPowSubmodule I N (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)))
  let Φ : Fin n → (J.toSheafOfModules ⟶ G) := fun k ↦
    idealPowModuleHomOfLE I _ (Finset.le_sup (Finset.mem_univ k)) ≫ Ψ k
  have htop : ∀ W : SmallEtale B S hS Y.1, (W ⟶ C) → J.obj (op W) = ⊤ := fun W g ↦
    idealPowSubmodule_obj_eq_top_of_range_subset_idealUnitLocus B S hS Y I N _ W
      ((range_subset_of_hom g).trans hIC.ge)
  refine ⟨J, Φ, isQuasicoherentOnSite_idealPowModule B S hS Y I _ hN hIq
    (isCoherent_structureSheaf B S hS Y.1 Y.2) N, htop, fun k W g a ha ↦ ?_⟩
  have h1 : SheafOfModules.unitOf (1 : chartRing B S hS Y.1 Y.2 W) ∈ J.obj (op W) :=
    (htop W g).symm ▸ Submodule.mem_top
  have hy : (⟨_, ha⟩ : J.toSheafOfModules.val.obj (op W)) =
      a • (⟨_, h1⟩ : J.toSheafOfModules.val.obj (op W)) := Subtype.ext (mul_one a).symm
  exact (congrArg _ hy).trans ((((Φ k).val.app (op W)).hom.map_smul a _).trans
    (congrArg (a • ·) (hΨ k W g _)))

/-- If a finite sum of morphisms from a sheaf of ideals `J` is not zero, then there is a summand and
`J ≠ 0`. -/
private theorem pos_and_ne_bot_of_biproduct_desc_ne_zero {n : ℕ}
    {J : (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))).Submodule}
    {G : Modules.{u, u} B S hS Y.1 Y.2} {Φ : Fin n → (J.toSheafOfModules ⟶ G)}
    (h : biproduct.desc Φ ≠ 0) : 0 < n ∧ J ≠ ⊥ := by
  refine ⟨Nat.pos_of_ne_zero ?_, ?_⟩
  · rintro rfl
    exact h (biproduct.hom_ext' _ _ fun j ↦ j.elim0)
  · rintro rfl
    exact h (biproduct.hom_ext' _ _ fun j ↦
      (SheafOfModules.Submodule.isZero_toSheafOfModules_bot _).eq_of_src _ _)

/-- Let `Y` be a reduced Noetherian algebraic space with irreducible `|Y|`, and `G` a coherent
module with support `|Y|`.  Then there are `r > 0`, a nonzero quasi-coherent sheaf of ideals `ℐ` and
an injective morphism `ℐ^{⊕ r} ⟶ G` whose cokernel has support in a proper closed subset. -/
theorem exists_mono_biproduct_idealSheaf_cokernel_support_subset
    (hN : IsNoetherian B S hS Y.1)
    (hred : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsReduced V))
    (hirr : IrreducibleSpace (points B S hS Y.1))
    (G : Modules.{u, u} B S hS Y.1 Y.2) (hG : IsCoherent B S hS Y.1 Y.2 G)
    (hsupp : supportOfSheaf B S hS Y.1 ((SheafOfModules.toSheaf _).obj G) = Set.univ) :
    ∃ (r : ℕ) (J : (SheafOfModules.unit
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Y.1 Y.2).O))).Submodule),
      J.toSheafOfModules.IsQuasicoherentOnSite ∧ 0 < r ∧ J ≠ ⊥ ∧
      ∃ ψ : (⨁ fun _ : Fin r ↦ J.toSheafOfModules) ⟶ G,
        Mono ψ ∧ ∃ (Q : Modules.{u, u} B S hS Y.1 Y.2) (q : G ⟶ Q) (hq : ψ ≫ q = 0),
          Nonempty (IsColimit (CokernelCofork.ofπ q hq)) ∧
          ∃ T : Set (points B S hS Y.1), IsClosed T ∧ T ≠ Set.univ ∧
            supportOfSheaf B S hS Y.1 ((SheafOfModules.toSheaf _).obj Q) ⊆ T := by
  obtain ⟨x⟩ : Nonempty (points B S hS Y.1) := inferInstance
  obtain ⟨C, hCoi, hCaff, ⟨c⟩, n, ⟨b⟩⟩ :=
    exists_isOpenImmersion_isAffine_chart_basis B S hS Y hN hred x G hG
  obtain ⟨p, -⟩ := surjective_pointsToScheme B S hS C.obj.left c
  obtain ⟨I, hIq, hIC⟩ := exists_idealUnitLocus_eq_range B S hS Y hCoi
  obtain ⟨J, Φ, hJq, htop, hval⟩ :=
    exists_idealSheaf_hom_val_app_eq_smul B S hS Y hCoi I hIq hIC hN G hG b
  have hGcart := isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS Y.1 Y.2 G
    hG.toIsQuasicoherentOnSite
  have hInon : (idealUnitLocus B S hS Y I).Nonempty := hIC ▸ ⟨_, p, rfl⟩
  have hmapC : ∀ W : SmallEtale B S hS Y.1, I.obj (op W) = ⊤ → Nonempty (W ⟶ C) := fun W hW ↦
    nonempty_hom_of_range_subset hCoi
      ((range_subset_idealUnitLocus_of_eq_top B S hS Y I W hW).trans hIC.le)
  have hcok := supportOfSheaf_cokernel_subset_idealZeroLocus_of_surjective_affine B S hS Y I
    (biproduct.desc Φ) (exists_biproduct_desc_val_app_eq_of_val_app_eq_smul B S hS Y hCaff hGcart b
      I J Φ hmapC (fun W g a ↦ (htop W g).symm ▸ Submodule.mem_top) hval)
  have hTne : idealZeroLocus B S hS Y I ≠ Set.univ := by
    simpa [idealZeroLocus, Set.nonempty_iff_ne_empty] using hInon
  have hnz : biproduct.desc Φ ≠ 0 := by
    intro h0
    have _ := cokernel.π_of_zero h0
    rw [← supportOfSheaf_eq_of_iso B S hS Y
      (asIso (cokernel.π (C := Modules.{u, u} B S hS Y.1 Y.2) (biproduct.desc Φ))), hsupp] at hcok
    exact hTne (Set.eq_univ_of_univ_subset hcok)
  obtain ⟨hn, hJne⟩ := pos_and_ne_bot_of_biproduct_desc_ne_zero B S hS Y hnz
  exact ⟨n, J, hJq, hn, hJne, biproduct.desc Φ,
    mono_biproduct_desc_of_injective_on_affine_idealUnitCharts B S hS Y hred hirr I hInon J Φ
      (forall_eq_zero_of_sum_val_app_eq_zero_of_val_app_eq_smul B S hS Y hCaff hGcart b I J Φ
        hmapC hval), _, _, cokernel.condition _, ⟨cokernelIsCokernel _⟩, _,
    (isOpen_idealUnitLocus B S hS Y I).isClosed_compl, hTne, hcok⟩

end Integral

/-! ### Direct images along a closed immersion -/

section Pushforward

variable {Z X : AlgebraicSpaces B S hS}

/-- The direct image of a quasi-coherent sheaf of ideals along a closed immersion into a locally
Noetherian algebraic space is coherent. -/
theorem isCoherent_modulePushforward_quasicoherentIdeal
    (hX : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom) (I : QuasicoherentIdeals B S hS Z) :
    IsCoherent B S hS X.1 X.2 ((modulePushforward B S hS i).obj I.1.toSheafOfModules) := by
  have : Fact (HasEtaleLocalProperty B S hS X.1
    (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨hX⟩
  have _ : Mono ((modulePushforward B S hS i).map I.1.ι) :=
    mono_modulePushforward_map B S hS i _ (SheafOfModules.Submodule.instMonoι I.1)
  exact isCoherent_of_mono_of_isQuasicoherentOnSite B S hS X.1 X.2
    ((modulePushforward B S hS i).map I.1.ι)
    (isQuasicoherentOnSite_modulePushforward_of_isClosedImmersion B S hS i hi _ I.2)
    (isCoherent_structureSheafPushforward B S hS hX i hi)

/-- A closed subspace of a Noetherian algebraic space is Noetherian. -/
theorem isNoetherian_closedSubfunctor
    (X : AlgebraicSpaces B S hS) (hX : IsNoetherian B S hS X.1) {Z : Subfunctor X.1}
    (hZ : IsClosedSubspace B S hS Z) : IsNoetherian B S hS Z.toFunctor :=
  ⟨isQuasiCompactSpace_of_isImmersion_of_isNoetherian B S hS X.2 hZ.1 hX Z.ι
      (isImmersion_of_isClosedImmersion B S hS hZ.2),
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ.1 hX.2.1
      (isQuasiSeparated_of_isClosedImmersion B S hS hZ.2),
    isLocallyNoetherian_of_isLocallyOfFiniteType B S hS hZ.1 X.2 Z.ι
      (isLocallyOfFiniteType_of_isClosedImmersion B S hS Z.ι hZ.2) hX.2.2⟩

end Pushforward

/-! ### The general case -/

section Tag07UQ

variable (X : AlgebraicSpaces B S hS)

variable {X} in
/-- Let `i_*G` be isomorphic to a coherent module `F`, for the immersion `i` of the scheme-theoretic
support `Z` of `F`.  Then the support of `G` is `|Z|`. -/
private theorem supportOfSheaf_eq_univ_of_iso_schemeTheoreticSupport
    {F : Modules.{u, u} B S hS X.1 X.2} (coh : IsCoherent B S hS X.1 X.2 F)
    (hZ : IsClosedSubspace B S hS (schemeTheoreticSupport B S hS X F))
    {G : Modules.{u, u} B S hS (closedSubfunctorSpace B S hS hZ).1
      (closedSubfunctorSpace B S hS hZ).2}
    (hG : IsCoherent B S hS (closedSubfunctorSpace B S hS hZ).1
      (closedSubfunctorSpace B S hS hZ).2 G)
    (e : (modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj G ≅ F) :
    supportOfSheaf B S hS (closedSubfunctorSpace B S hS hZ).1 ((SheafOfModules.toSheaf _).obj G) =
      Set.univ := by
  have _ := isFiniteTypeOnSite_of_isCoherentOnSite B S hS (closedSubfunctorSpace B S hS hZ) G
  have h := supportOfSheaf_modulePushforward_eq_image_of_isClosedImmersion B S hS
    (closedSubfunctorι B S hS hZ) hZ.2 G
    (isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS _ hZ.1 G)
  rw [supportOfSheaf_eq_of_iso B S hS X e,
    supportOfSheaf_eq_range_pointsMap_schemeTheoreticSupport B S hS X F
      coh.toIsQuasicoherentOnSite (isFiniteTypeOnSite_of_isCoherentOnSite B S hS X F),
    ← Set.image_univ] at h
  exact (Set.image_injective.2 (pointsMap_hom_injective_of_isClosedImmersion B S hS
    (closedSubfunctorι B S hS hZ) hZ.2) h).symm

/-- A finite direct sum of copies of a quasi-coherent sheaf of ideals on a locally Noetherian
algebraic space is coherent. -/
private theorem isCoherent_biproduct_idealSheaf (Z : AlgebraicSpaces B S hS)
    (hZ : HasEtaleLocalProperty B S hS Z.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (J : (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))).Submodule)
    (hJ : J.toSheafOfModules.IsQuasicoherentOnSite) (r : ℕ) :
    IsCoherent B S hS Z.1 Z.2 (⨁ fun _ : Fin r ↦ J.toSheafOfModules) := by
  have : Fact (HasEtaleLocalProperty B S hS Z.1
    (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨hZ⟩
  have _ : Mono J.ι := SheafOfModules.Submodule.instMonoι J
  exact isCoherent_biproductConst B S hS _ _ _ (isCoherent_of_mono_of_isQuasicoherentOnSite B S hS
    _ _ J.ι hJ (isCoherent_structureSheaf B S hS _ _)) r

variable {X} in
/-- Let `i : Z ⟶ X` be a closed immersion and `ψ : P ⟶ G` a morphism on `Z` whose cokernel has
support in the closed subset `T`.  Then the cokernel of `i_* P ⟶ i_* G ≅ F` has support in `i(T)`.
-/
private theorem supportOfSheaf_cokernel_modulePushforward_subset {Z : AlgebraicSpaces B S hS}
    (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom) {P G Q : Modules.{u, u} B S hS Z.1 Z.2}
    (ψ : P ⟶ G) {q : G ⟶ Q} {w : ψ ≫ q = 0} (hq : IsColimit (CokernelCofork.ofπ q w))
    {T : Set (points B S hS Z.1)} (hT : IsClosed T)
    (hQ : supportOfSheaf B S hS Z.1 ((SheafOfModules.toSheaf _).obj Q) ⊆ T)
    {F : Modules.{u, u} B S hS X.1 X.2} (e : (modulePushforward B S hS i).obj G ≅ F) :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj
      (cokernel (C := Modules.{u, u} B S hS X.1 X.2)
        ((modulePushforward B S hS i).map ψ ≫ e.hom))) ⊆
        pointsMap B S hS _ i.hom '' T := by
  have e₁ : cokernel (C := Modules.{u, u} B S hS X.1 X.2)
        ((modulePushforward B S hS i).map ψ ≫ e.hom) ≅
      cokernel (C := Modules.{u, u} B S hS X.1 X.2) ((modulePushforward B S hS i).map ψ) :=
    cokernelCompIsIso _ _
  have e₂ : cokernel (C := Modules.{u, u} B S hS Z.1 Z.2) ψ ≅ Q :=
    (cokernelIsCokernel ψ).coconePointUniqueUpToIso hq
  rw [supportOfSheaf_eq_of_iso B S hS X (e₁.trans (modulePushforwardCokernelIso B S hS i hi ψ))]
  refine supportOfSheaf_modulePushforward_subset_of_isClosed B S hS i _ _
    (isClosedMorphism_of_isClosedImmersion B S hS Z.2 X.2 i.hom hi T hT) ?_
  rw [supportOfSheaf_eq_of_iso B S hS _ e₂]
  exact hQ.trans (Set.subset_preimage_image _ _)

/-- Let `ℱ` be a coherent module on a Noetherian algebraic space `X` whose scheme-theoretic support
`i : Z ⟶ X` is reduced with irreducible `|Z|`.  Then there are `r > 0`, a nonzero quasi-coherent
sheaf of ideals `ℐ` on `Z` and an injective morphism `i_*(ℐ^{⊕ r}) ⟶ ℱ` of coherent modules whose
cokernel has support in a proper closed subset of `|Z|`. -/
@[stacks 07UQ]
theorem exists_mono_modulePushforward_idealSum_of_schemeTheoreticSupport
    (noeth : IsNoetherian B S hS X.1) (F : Modules.{u, u} B S hS X.1 X.2)
    (coh : IsCoherent B S hS X.1 X.2 F)
    (redIrr : IsReducedIrreducible B S hS (schemeTheoreticSupport B S hS X F)) :
    ∃ hZ : IsClosedSubspace B S hS (schemeTheoreticSupport B S hS X F),
      ∃ (r : ℕ) (I : (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS
          (closedSubfunctorSpace B S hS hZ).1 (closedSubfunctorSpace B S hS hZ).2).O))).Submodule),
        I.toSheafOfModules.IsQuasicoherentOnSite ∧ 0 < r ∧ I ≠ ⊥ ∧
        IsCoherent B S hS X.1 X.2 ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj
          (⨁ fun _ : Fin r ↦ I.toSheafOfModules)) ∧
        ∃ φ : (modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj
            (⨁ fun _ : Fin r ↦ I.toSheafOfModules) ⟶ F, Mono φ ∧
          ∃ (Q : Modules.{u, u} B S hS X.1 X.2) (q : F ⟶ Q) (w : φ ≫ q = 0),
            Nonempty (IsColimit (CokernelCofork.ofπ q w)) ∧
            ∃ T : Set (points B S hS (schemeTheoreticSupport B S hS X F).toFunctor),
              IsClosed T ∧ T ≠ Set.univ ∧
              supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj Q) ⊆
                pointsMap B S hS _ (closedSubfunctorι B S hS hZ).hom '' T := by
  have : Fact (HasEtaleLocalProperty B S hS X.1
    (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨noeth.2.2⟩
  obtain ⟨hZ, G, hGq, ⟨eG⟩⟩ := exists_module_on_schemeTheoreticSupport B S hS X F
    coh.toIsQuasicoherentOnSite coh.toIsCoherentOnSite.isFiniteType
  let i := closedSubfunctorι B S hS hZ
  have hGc := isCoherent_of_modulePushforward_closedSubspace B S hS X noeth.2.2 F
    ⟨schemeTheoreticSupport B S hS X F, hZ⟩ G hGq eG
  have hZN := isNoetherian_closedSubfunctor B S hS X noeth hZ
  obtain ⟨r, J, hJq, hr, hJne, ψ, hψ, Q, q, hq, ⟨hcol⟩, T, hT, hTne, hQ⟩ :=
    exists_mono_biproduct_idealSheaf_cokernel_support_subset B S hS
      (closedSubfunctorSpace B S hS hZ) hZN redIrr.1 redIrr.2 G hGc
      (supportOfSheaf_eq_univ_of_iso_schemeTheoreticSupport B S hS coh hZ hGc eG)
  let φ := (modulePushforward B S hS i).map ψ ≫ eG.hom
  have hmono : Mono φ :=
    have _ : Mono ((modulePushforward B S hS i).map ψ) := mono_modulePushforward_map B S hS i ψ hψ
    have _ : Mono eG.hom := mono_of_mono_fac eG.hom_inv_id
    mono_comp _ _
  refine ⟨hZ, r, J, hJq, hr, hJne, ?_, φ, hmono,
    cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ,
    cokernel.π (C := Modules.{u, u} B S hS X.1 X.2) φ, cokernel.condition _,
    ⟨cokernelIsCokernel _⟩, T, hT, hTne,
    supportOfSheaf_cokernel_modulePushforward_subset B S hS i hZ.2 ψ hcol hT hQ eG⟩
  exact isCoherent_of_mono_of_isQuasicoherentOnSite B S hS X.1 X.2 φ
    (isQuasicoherentOnSite_modulePushforward_of_isClosedImmersion B S hS i hZ.2 _
      (isCoherent_biproduct_idealSheaf B S hS _ hZN.2.2 J hJq r).toIsQuasicoherentOnSite) coh

end Tag07UQ

end AlgebraicGeometry.Space

end
