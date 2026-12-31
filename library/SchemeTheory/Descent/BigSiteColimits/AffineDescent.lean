/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import SchemeTheory.Descent.BigSiteColimits.AffinePresentation

/-!
# Sheaves of modules that are locally spanned by global sections

Let `N` be a sheaf of modules on a ringed site with a terminal object `T`.

## Main definitions

* `SheafOfModules.globalSectionSpan`: the span of the restrictions of the sections over `T`.
* `SheafOfModules.IsLocallySpannedBySections`: every section is locally in this span.
* `SheafOfModules.HasLocallySpannedRelations`: the kernel of every epimorphism from a coproduct of
  copies of the structure sheaf is locally spanned by its sections over `T`.
* `SheafOfModules.JointlyDetectsRange`: a section over `T` is in the image of a morphism if its
  restrictions along a family are.

## Main results

* `SheafOfModules.isGeneratedByUnit_of_isLocallySpannedBySections`: a module that is locally spanned
  by global sections is a quotient of a coproduct of copies of the structure sheaf.
* `SheafOfModules.hasGeneratedRelations_of_isLocallySpannedBySections`: the same for the relations.
* `SheafOfModules.surjective_val_app_of_jointlyDetectsRange`: a locally surjective morphism is
  surjective on the sections over `T` if every covering of `T` contains a family that detects its
  image.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u v r m t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- The submodule of `N(W)` spanned by the restrictions of the sections over the terminal object
`T`. -/
noncomputable def globalSectionSpan {T : C} (hT : IsTerminal T) (N : SheafOfModules.{m} R)
    (W : C) : Submodule (R.obj.obj (op W)) (N.val.obj (op W)) :=
  Submodule.span _ (Set.range fun x : N.val.obj (op T) ↦ N.val.overTerminal hT x (op W))

/-- The submodule `globalSectionSpan` is the span of the image of the restriction map from `T` to
`W`. -/
lemma globalSectionSpan_eq_span_range {T : C} (hT : IsTerminal T) (N : SheafOfModules.{m} R)
    (W : C) :
    N.globalSectionSpan hT W =
      Submodule.span (R.obj.obj (op W)) (Set.range (N.val.restrictₛₗ (hT.from W).op)) := rfl

/-- The restriction of a section over `T` lies in `globalSectionSpan`. -/
lemma overTerminal_mem_globalSectionSpan {T : C} (hT : IsTerminal T) (N : SheafOfModules.{m} R)
    (W : C) (x : N.val.obj (op T)) :
    N.val.overTerminal hT x (op W) ∈ N.globalSectionSpan hT W :=
  Submodule.subset_span ⟨x, rfl⟩

/-- Restriction maps `globalSectionSpan` to `globalSectionSpan`. -/
lemma restrict_mem_globalSectionSpan {T : C} (hT : IsTerminal T) (N : SheafOfModules.{m} R)
    {V W : C} (g : W ⟶ V) {n : N.val.obj (op V)} (hn : n ∈ N.globalSectionSpan hT V) :
    N.val.restrictₛₗ g.op n ∈ N.globalSectionSpan hT W := by
  induction hn using Submodule.span_induction with
  | mem n hn =>
    obtain ⟨x, rfl⟩ := hn
    rw [PresheafOfModules.restrictₛₗ_apply, N.val.overTerminal_map hT x g.op]
    exact N.overTerminal_mem_globalSectionSpan hT W x
  | zero => rw [map_zero]; exact zero_mem _
  | add n n' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul a n _ h => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ h

/-- Every section of `N` is locally a linear combination of restrictions of sections over the
terminal object `T`. -/
def IsLocallySpannedBySections {T : C} (hT : IsTerminal T) (N : SheafOfModules.{m} R) : Prop :=
  ∀ (V : C) (n : N.val.obj (op V)), ∃ S : Sieve V, S ∈ J V ∧
    ∀ ⦃W : C⦄ (g : W ⟶ V), S g → N.val.restrictₛₗ g.op n ∈ N.globalSectionSpan hT W

/-- The span of the restrictions of a family of sections over `T` lies in the image of the morphism
from the coproduct of copies of the structure sheaf given by the family. -/
lemma globalSectionSpan_le_range_sigmaDesc {T : C} (hT : IsTerminal T)
    {N : SheafOfModules.{max t r} R} {I : Type (max t r)}
    [HasCoproduct fun _ : I ↦ uliftForPresentation.{u, v, r, r, t} (unit R)]
    (s : I → N.val.obj (op T)) (W : C) :
    Submodule.span (R.obj.obj (op W))
        (Set.range fun i ↦ N.val.overTerminal hT (s i) (op W)) ≤
      LinearMap.range
        ((Sigma.desc fun i ↦ fromUliftUnit.{u, v, r, t} hT (s i)).val.app (op W)).hom := by
  refine Submodule.span_le.2 ?_
  rintro y ⟨i, rfl⟩
  refine ⟨(Sigma.ι (fun _ : I ↦ uliftForPresentation.{u, v, r, r, t} (unit R)) i).val.app
    (op W) (uliftUnitGen.{u, v, r, t} R (op W)), ?_⟩
  have h := congrArg
    (fun φ : uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ N ↦
      φ.val.app (op W) (uliftUnitGen.{u, v, r, t} R (op W)))
    (Sigma.ι_comp_desc (fun j ↦ fromUliftUnit.{u, v, r, t} hT (s j)) i)
  refine h.trans ?_
  rw [fromUliftUnit_val_app]
  exact ModuleCat.uliftSelfHom_uliftSelfGen.{r, t} _ _

/-- A sheaf of modules that is locally spanned by its sections over `T` is a quotient of a coproduct
of copies of the structure sheaf. -/
theorem isGeneratedBy_of_isLocallySpannedBySections {T : C} (hT : IsTerminal T)
    {N : SheafOfModules.{max t r} R}
    [HasCoproduct fun _ : N.val.obj (op T) ↦ uliftForPresentation.{u, v, r, r, t} (unit R)]
    (h : N.IsLocallySpannedBySections hT) :
    IsGeneratedBy (uliftForPresentation.{u, v, r, r, t} (unit R)) N := by
  refine isGeneratedBy_of_epi_sigmaDesc.{u, v, r, t} hT (fun x ↦ x) ?_
  refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _ ⟨fun {W} n ↦ ?_⟩
  obtain ⟨S, hS, hspan⟩ := h W n
  refine J.superset_covering (fun W' g hg ↦ ?_) hS
  obtain ⟨y, hy⟩ := globalSectionSpan_le_range_sigmaDesc.{u, v, r, t} hT (fun x ↦ x) W'
    (hspan g hg)
  exact ⟨y, hy⟩

/-- The lift to a higher universe of a section in `globalSectionSpan` lies in
`globalSectionSpan`. -/
lemma up_mem_globalSectionSpan_uliftForPresentation {T : C} (hT : IsTerminal T)
    (M : SheafOfModules.{m} R) (W : C) {x : M.val.obj (op W)}
    (hx : x ∈ M.globalSectionSpan hT W) :
    (ULift.up x : ULift.{max u v r} (M.val.obj (op W))) ∈
      (uliftForPresentation.{u, v, r, m, max u v r} M).globalSectionSpan hT W := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    exact Submodule.subset_span ⟨ULift.up z, rfl⟩
  | zero => exact zero_mem _
  | add y y' _ _ hy hy' => exact add_mem hy hy'
  | smul a y _ hy => exact Submodule.smul_mem _ a hy

/-- If `M` is locally spanned by its sections over `T`, then so is its lift to a higher universe. -/
theorem isLocallySpannedBySections_uliftForPresentation {T : C} (hT : IsTerminal T)
    {M : SheafOfModules.{m} R} (h : M.IsLocallySpannedBySections hT) :
    (uliftForPresentation.{u, v, r, m, max u v r} M).IsLocallySpannedBySections hT := by
  intro V n
  obtain ⟨S, hS, hspan⟩ := h V n.down
  exact ⟨S, hS, fun {W} g hg ↦ up_mem_globalSectionSpan_uliftForPresentation hT M W (hspan g hg)⟩

/-- The statement `isGeneratedBy_of_isLocallySpannedBySections` in the universe of global
presentations. -/
private theorem isGeneratedBy_of_isLocallySpanned_max {T : C} (hT : IsTerminal T)
    {Z : SheafOfModules.{max u v r m} R} (h : Z.IsLocallySpannedBySections hT) :
    IsGeneratedBy (uliftForPresentation.{u, v, r, r, max u v m} (unit R)) Z := by
  have h1 : HasSheafify J AddCommGrpCat.{max u v r m} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v r m, v, u} J
  have h2 : J.WEqualsLocallyBijective AddCommGrpCat.{max u v r m} :=
    _root_.AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v r m,
      u, v} J
  exact isGeneratedBy_of_isLocallySpannedBySections.{u, v, r, max u v m} hT h

/-- A sheaf of modules that is locally spanned by its sections over `T` satisfies
`IsGeneratedByUnit`. -/
theorem isGeneratedByUnit_of_isLocallySpannedBySections {T : C} (hT : IsTerminal T)
    {M : SheafOfModules.{m} R} (h : M.IsLocallySpannedBySections hT) :
    M.IsGeneratedByUnit := by
  exact isGeneratedBy_of_isLocallySpanned_max.{u, v, r, m} hT
    (isLocallySpannedBySections_uliftForPresentation hT h)

/-- The kernel of every epimorphism from a coproduct of copies of the structure sheaf to `M` is
locally spanned by its sections over `T`. -/
def HasLocallySpannedRelations {T : C} (hT : IsTerminal T) (M : SheafOfModules.{m} R) : Prop :=
  ∀ (I : Type (max u v r m)) (P : SheafOfModules.{max u v r m} R)
    (ι : ∀ _ : I, uliftForPresentation.{u, v, r, r, max u v m} (unit R) ⟶ P),
    IsColimit (Cofan.mk P ι) →
    ∀ b : P ⟶ uliftForPresentation.{u, v, r, m, max u v r} M, Epi b →
    ∀ (Z : SheafOfModules.{max u v r m} R) (k : Z ⟶ P) (hk : k ≫ b = 0),
      IsLimit (KernelFork.ofι k hk) → Z.IsLocallySpannedBySections hT

/-- The property `HasLocallySpannedRelations` implies `HasGeneratedRelations`. -/
theorem hasGeneratedRelations_of_isLocallySpannedBySections {T : C} (hT : IsTerminal T)
    (M : SheafOfModules.{m} R) (h : M.HasLocallySpannedRelations hT) :
    M.HasGeneratedRelations := by
  intro I P ι hP b hb Z k hk hZ
  exact isGeneratedBy_of_isLocallySpanned_max.{u, v, r, m} hT (h I P ι hP b hb Z k hk hZ)

/-- A section of `N` over `T` lies in the image of `b` if its restrictions along the family `g`
do. -/
def JointlyDetectsRange {P N : SheafOfModules.{m} R} (b : P ⟶ N) {T : C} {I : Type w}
    {V : I → C} (g : ∀ i, V i ⟶ T) : Prop :=
  ∀ n : N.val.obj (op T),
    (∀ i, N.val.restrictₛₗ (g i).op n ∈ LinearMap.range (b.val.app (op (V i))).hom) →
      n ∈ LinearMap.range (b.val.app (op T)).hom

/-- A locally surjective morphism is surjective on the sections over `T` if every covering sieve of
`T` contains a family that detects its image. -/
theorem surjective_val_app_of_jointlyDetectsRange {T : C} {P N : SheafOfModules.{m} R}
    (b : P ⟶ N)
    (hb : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R.obj).map b.val))
    (hdet : ∀ S : Sieve T, S ∈ J T → ∃ (I : Type w) (V : I → C) (g : ∀ i, V i ⟶ T),
      (∀ i, S (g i)) ∧ JointlyDetectsRange.{w} b g) :
    Function.Surjective (b.val.app (op T)) := by
  intro n
  have := hb
  obtain ⟨I, V, g, hgS, hjd⟩ := hdet _
    (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf R.obj).map b.val) (U := op T) n)
  exact hjd n fun i ↦ by obtain ⟨y, hy⟩ := hgS i; exact ⟨y, hy⟩

end SheafOfModules
