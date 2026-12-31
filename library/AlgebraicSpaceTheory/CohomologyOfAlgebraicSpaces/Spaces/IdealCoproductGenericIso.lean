/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealCoproductGenericIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealSupportIrreducible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite

/-!
# Morphisms determined over the complement of `V(J)`

Let `J` be a sheaf of ideals on an algebraic space `X` whose unit locus, the complement of `V(J)`,
is not empty.

## Main definitions

* `spaceStructureSheafModule`: the structure sheaf as a module.
* `modulePushforwardBiproductConstIso`: the direct image commutes with finite direct sums of copies.

## Main results

* `eq_zero_of_val_app_eq_zero_on_idealUnitCharts`: on a reduced and irreducible space a morphism to
  the structure sheaf that is zero over the unit locus is zero.
* `supportOfSheaf_cokernel_subset_idealZeroLocus_of_surjective`: the cokernel of a morphism that is
  surjective over the unit locus has support in `V(J)`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 07UQ
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The structure sheaf of an algebraic space, as a module over itself. -/
noncomputable abbrev spaceStructureSheafModule : Modules.{u, u} B S hS X.1 X.2 :=
  SheafOfModules.unit (structureRingSheaf B S hS X)

/-- A composite of morphisms of sheaves of modules, on a section. -/
private theorem comp_val_app_section {C : Type*} [Category* C] {JJ : GrothendieckTopology C}
    {R : Sheaf JJ RingCat.{u}} {P P' Q : SheafOfModules.{u} R}
    (f : P ⟶ P') (g : P' ⟶ Q) (V : Cᵒᵖ)
    (t : P.val.obj V) : (f ≫ g).val.app V t = g.val.app V (f.val.app V t) := rfl

/-- A composite of morphisms of sheaves of modules that is zero is zero on sections. -/
private theorem comp_val_app_section_eq_zero {C : Type*} [Category* C] {JJ : GrothendieckTopology C}
    {R : Sheaf JJ RingCat.{u}} {P P' Q : SheafOfModules.{u} R}
    (f : P ⟶ P') (g : P' ⟶ Q) (h : f ≫ g = 0) (V : Cᵒᵖ)
    (t : P.val.obj V) : g.val.app V (f.val.app V t) = 0 :=
  (comp_val_app_section f g V t).symm.trans (congrArg (fun φ ↦ φ.val.app V t) h)

/-- A morphism of modules vanishing on every section over every chart is zero. -/
private theorem eq_zero_of_forall_val_app_section {P Q : Modules.{u, u} B S hS X.1 X.2}
    (ψ : P ⟶ Q) (h : ∀ V t, ψ.val.app V t = 0) : ψ = 0 := by
  ext V t
  exact h V t

/-- Restriction of a section of the structure sheaf is restriction of functions. -/
private theorem unit_val_map_apply {U V : SmallEtale B S hS X.1} (f : V ⟶ U)
    (x : (structureRingSheaf B S hS X).obj.obj (op U)) :
    (SheafOfModules.unit (structureRingSheaf B S hS X)).val.map f.op x =
      chartRestrict (hF := X.2) f x := rfl

/-- Let `X` be reduced with irreducible space of points and `J` a sheaf of ideals with nonempty unit
locus.  A nonzero function on a chart restricts to a unit on some nonempty chart on which `J` is the
unit ideal. -/
private theorem exists_isUnit_chartRestrict_of_ne_zero
    (hred : HasEtaleLocalProperty B S hS X.1 (fun Y : Scheme.{u} ↦ IsReduced Y))
    (hirr : IrreducibleSpace (points B S hS X.1))
    (J : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hJ : (idealUnitLocus B S hS X J).Nonempty) (V : SmallEtale B S hS X.1)
    (s : Γ(chartScheme V, ⊤)) (hs : s ≠ 0) :
    ∃ (W : SmallEtale B S hS X.1) (g : W ⟶ V), J.obj (op W) = ⊤ ∧
      Nonempty (chartScheme W) ∧ IsUnit (chartRestrict (hF := X.2) g s) := by
  have _ : IsReduced (chartScheme V) := isReduced_chartScheme B S hS X hred V
  obtain ⟨c, hc⟩ := nonempty_basicOpen_of_ne_zero (chartScheme V) hs
  let O : (chartScheme V).Opens := (chartScheme V).basicOpen s
  let W : SmallEtale B S hS X.1 := openChart B S hS X.1 V O
  let g : W ⟶ V := openChartInclusion B S hS X.1 V O
  have hunit : IsUnit (chartRestrict (hF := X.2) g s) :=
    isUnit_chartRestrict_basicOpenChart B S hS X V s
  obtain ⟨p, -⟩ := surjective_pointsToScheme B S hS
    ((SmallEtale.toOver B S hS X.1).obj W) (⟨c, hc⟩ : (O : Type u))
  have hWopen : IsOpen (Set.range (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.1.hom)) :=
    (isOpenMap_pointsMap_of_presheafEtale B S hS W.1.hom W.property).isOpen_range
  obtain ⟨_, ⟨q, rfl⟩, hxU⟩ := ((isOpen_idealUnitLocus B S hS X J).dense hJ).inter_open_nonempty
    _ hWopen ⟨_, ⟨p, rfl⟩⟩
  obtain ⟨W', g', hW'top, z, -⟩ :=
    (mem_idealUnitLocus_iff_exists_over B S hS X J W q).mp hxU
  refine ⟨W', g' ≫ g, hW'top, ⟨pointsToScheme B S hS _ z⟩, ?_⟩
  have h : chartRestrict (hF := X.2) (g' ≫ g) s =
      chartRestrict (hF := X.2) g' (chartRestrict (hF := X.2) g s) :=
    congrArg (fun r : (structureRingSheaf B S hS X).obj.obj (op V) →+*
      (structureRingSheaf B S hS X).obj.obj (op W') ↦ r s) (chartRestrict_comp g g')
  exact h ▸ hunit.map (chartRestrict (hF := X.2) g')

/-- Let `X` be reduced with irreducible space of points, and `J` a sheaf of ideals with nonempty
unit locus.  A morphism `K ⟶ 𝒪_X` that is zero over every chart on which `J` is the unit ideal is
zero. -/
theorem eq_zero_of_val_app_eq_zero_on_idealUnitCharts
    (hred : HasEtaleLocalProperty B S hS X.1 (fun Y : Scheme.{u} ↦ IsReduced Y))
    (hirr : IrreducibleSpace (points B S hS X.1))
    (J : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hJ : (idealUnitLocus B S hS X J).Nonempty)
    {K : Modules.{u, u} B S hS X.1 X.2}
    (θ : K ⟶ spaceStructureSheafModule B S hS X)
    (hθ : ∀ W : SmallEtale B S hS X.1, J.obj (op W) = ⊤ →
      ∀ x : K.val.obj (op W), θ.val.app (op W) x = 0) :
    θ = 0 := by
  refine eq_zero_of_forall_val_app_section B S hS X θ fun ⟨V⟩ t ↦ ?_
  by_contra hst
  obtain ⟨W, g, hW, ⟨z⟩, hunit⟩ :=
    exists_isUnit_chartRestrict_of_ne_zero B S hS X hred hirr J hJ V (θ.val.app (op V) t) hst
  have hzero : chartRestrict (hF := X.2) g (θ.val.app (op V) t) = 0 :=
    (unit_val_map_apply B S hS X g _).symm.trans
      ((PresheafOfModules.naturality_apply θ.val g.op t).symm.trans (hθ W hW _))
  exact one_ne_zero_structureRingSheaf_obj B S hS W z
    (isUnit_zero_iff.1 (hzero ▸ hunit)).symm

/-- If `φ : P ⟶ F` is surjective on the sections over every chart above `W`, then its cokernel has
no nonzero section over `W`. -/
theorem subsingleton_cokernel_val_obj_of_forall_surjective
    {P F : Modules.{u, u} B S hS X.1 X.2} (φ : P ⟶ F) (W : SmallEtale B S hS X.1)
    (h : ∀ W' : SmallEtale B S hS X.1, (W' ⟶ W) →
      ∀ s : F.val.obj (op W'), ∃ y : P.val.obj (op W'), φ.val.app (op W') y = s) :
    Subsingleton ((cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ).val.obj (op W)) := by
  have hzero : ∀ t : (cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ).val.obj (op W), t = 0 := by
    intro t
    obtain ⟨Sv, hSv, hcov⟩ := DCAG.SheafOfModules.EpiMono.exists_covering_of_epi
      (cokernel.π (C := Modules.{u, u} B S hS X.1 X.2) φ) t
    refine (Presheaf.IsSheaf.isSeparated
      (cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ).isSheaf) W Sv hSv t 0 ?_
    intro Y f hf
    obtain ⟨b, hb⟩ := hcov f hf
    obtain ⟨y, hy⟩ := h Y f b
    have hz : (cokernel.π (C := Modules.{u, u} B S hS X.1 X.2) φ).val.app (op Y) b = 0 := by
      rw [← hy]
      exact comp_val_app_section_eq_zero φ _ (cokernel.condition _) (op Y) y
    rw [map_zero]
    exact hb.symm.trans hz
  exact ⟨fun a b ↦ by rw [hzero a, hzero b]⟩

/-- If `φ : P ⟶ F` is surjective on the sections over every chart on which `J` is the unit ideal,
then its cokernel has support in the zero locus of `J`. -/
theorem supportOfSheaf_cokernel_subset_idealZeroLocus_of_surjective
    (J : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    {P F : Modules.{u, u} B S hS X.1 X.2} (φ : P ⟶ F)
    (hsurj : ∀ W : SmallEtale B S hS X.1, J.obj (op W) = ⊤ →
      ∀ s : F.val.obj (op W), ∃ y : P.val.obj (op W), φ.val.app (op W) y = s) :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj
        (cokernel (C := Modules.{u, u} B S hS X.1 X.2) φ)) ⊆
      idealZeroLocus B S hS X J := by
  refine supportOfSheaf_subset_idealZeroLocus_of_forall_subsingleton B S hS X _ J ?_
  intro V hV W g
  refine subsingleton_cokernel_val_obj_of_forall_surjective B S hS X φ W ?_
  intro W' g' s
  exact hsurj W' (SheafOfModules.Submodule.unit_obj_eq_top_of_map J (g' ≫ g).op hV) s

/-! ### Direct images of finite direct sums -/

/-- The direct sum of `n` copies of `i_*M` is the direct image of the product of `n` copies of `M`.
-/
noncomputable def modulePushforwardBiproductConstIso {Y : AlgebraicSpaces B S hS} (i : Y ⟶ X)
    (n : ℕ) (M : Modules.{u, u} B S hS Y.1 Y.2) :
    (⨁ fun _ : Fin n ↦ (modulePushforward B S hS i).obj M) ≅
      (modulePushforward B S hS i).obj (∏ᶜ fun _ : Fin n ↦ M) :=
  have _ : PreservesLimits (modulePushforward B S hS i) :=
    (modulePullbackAdjunction B S hS i).rightAdjoint_preservesLimits
  biproduct.isoProduct _ ≪≫ (PreservesProduct.iso (modulePushforward B S hS i)
    (fun _ : Fin n ↦ M)).symm

end AlgebraicGeometry.Space

end
