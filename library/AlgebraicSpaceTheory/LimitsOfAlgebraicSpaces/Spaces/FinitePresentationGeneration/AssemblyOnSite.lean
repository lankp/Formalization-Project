/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationGeneration/AssemblyOnSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationGeneration.GeometryBiprod
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSite

/-!
# Sheaves of modules of finite presentation on a site

## Main results

* `isFinitePresentation_of_isZero`, `isFinitePresentation_sigma`: zero modules and finite direct
  sums are of finite presentation.
* `isFinitePresentationOnSite_of_isFinitePresentation`: finite presentations over a covering of the
  final object give finite presentations over a covering of each object.

## References

* [Stacks Project, Tag 07V9](https://stacks.math.columbia.edu/tag/07V9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v₁ u₁

namespace AlgebraicGeometry.Space.FpAssembly

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective

/-- Presheaves of modules have colimits. -/
local instance : HasColimitsOfSize.{u, u} (PresheafOfModules.{u} R.obj) :=
  @PresheafOfModules.hasColimitsOfSize _ _ R.obj
    (inferInstance : HasColimitsOfSize.{u, u} AddCommGrpCat.{u})

/-- Sheaves of modules have colimits. -/
local instance : HasColimitsOfSize.{u, u} (SheafOfModules.{u} R) := inferInstance

/-- Sheaves of modules have finite coproducts. -/
local instance : HasFiniteCoproducts (SheafOfModules.{u} R) :=
  @hasFiniteCoproducts_of_hasCoproducts.{u} _ _ fun _ ↦ HasColimitsOfSize.has_colimits_of_shape _

/-- Sheaves of modules have binary coproducts. -/
local instance : HasBinaryCoproducts (SheafOfModules.{u} R) :=
  HasColimitsOfSize.has_colimits_of_shape (self := hasColimitsOfSizeShrink.{0, 0} _) _

/-- A finite presentation of a zero module. -/
def presentationOfIsZero {M : SheafOfModules.{u} R} (hM : IsZero M) : M.Presentation :=
  SheafOfModules.presentationOfIsCokernelFree (𝟙 (SheafOfModules.free (R := R) PEmpty.{u + 1}))
    (0 : SheafOfModules.free PEmpty.{u + 1} ⟶ M) (by simp)
    (CokernelCofork.IsColimit.ofEpiOfIsZero _ inferInstance hM)

/-- The presentation of a zero module is finite. -/
instance presentationOfIsZero_isFinite {M : SheafOfModules.{u} R} (hM : IsZero M) :
    (presentationOfIsZero hM).IsFinite where
  isFiniteType_generators := ⟨inferInstanceAs (Finite PEmpty.{u + 1})⟩
  isFiniteType_relations := ⟨inferInstanceAs (Finite PEmpty.{u + 1})⟩

omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A zero module is of finite presentation. -/
theorem isFinitePresentation_of_isZero {M : SheafOfModules.{u} R} (hM : IsZero M) :
    M.IsFinitePresentation := by
  let q : M.QuasicoherentData :=
    { I := C
      X := id
      coversTop := fun U ↦ GrothendieckTopology.covering_of_eq_top J (by simp)
      presentation := fun U ↦ presentationOfIsZero
        ((SheafOfModules.overFunctor R U).map_isZero hM) }
  exact ⟨⟨q, ⟨fun U ↦ presentationOfIsZero_isFinite _⟩⟩⟩

/-- A zero object is of finite presentation. -/
instance containsZero_isFinitePresentation :
    (SheafOfModules.isFinitePresentation R).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := SheafOfModules.{u} R)
    exact ⟨Z, hZ, isFinitePresentation_of_isZero hZ⟩

/-- Modules of finite presentation are closed under binary coproducts. -/
instance isClosedUnderBinaryCoproducts_isFinitePresentation :
    (SheafOfModules.isFinitePresentation R).IsClosedUnderBinaryCoproducts where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    have h1 : (p.diag.obj ⟨.left⟩).IsFinitePresentation := p.prop_diag_obj ⟨.left⟩
    have h2 : (p.diag.obj ⟨.right⟩).IsFinitePresentation := p.prop_diag_obj ⟨.right⟩
    let e : X ≅ p.diag.obj ⟨.left⟩ ⊞ p.diag.obj ⟨.right⟩ :=
      p.isColimit.coconePointUniqueUpToIso (colimit.isColimit _) ≪≫
        HasColimit.isoOfNatIso (diagramIsoPair p.diag) ≪≫ (biprod.isoCoprod _ _).symm
    exact (SheafOfModules.isFinitePresentation R).prop_of_iso e.symm
      (DCAG.SheafOfModules.isFinitePresentation_biprod _ _ h1 h2)

/-- A finite direct sum of modules of finite presentation is of finite presentation. -/
theorem isFinitePresentation_sigma {ι : Type*} [Finite ι] (G : ι → SheafOfModules.{u} R)
    [HasCoproduct G] (hG : ∀ i, (G i).IsFinitePresentation) :
    (∐ G).IsFinitePresentation :=
  have : (SheafOfModules.isFinitePresentation R).IsClosedUnderFiniteCoproducts :=
    ObjectProperty.IsClosedUnderFiniteCoproducts.mk'
  (SheafOfModules.isFinitePresentation R).prop_coproduct hG

omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A module with finite presentations over a covering of the final object has finite presentations
over a covering of each object. -/
theorem isFinitePresentationOnSite_of_isFinitePresentation (M : SheafOfModules.{u} R)
    [M.IsFinitePresentation] : M.IsFinitePresentationOnSite := by
  have : ∀ (V W : C) (f : W ⟶ V), PreservesColimitsOfSize.{u, u}
      (SheafOfModules.overMap.{u} R f) :=
    fun _ _ f ↦ DCAG.SheafOfModules.overMap_preservesColimits R f
  obtain ⟨q, hq⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
  refine ⟨fun U ↦ ⟨Σ (W : C) (i : q.I), (W ⟶ U) × (W ⟶ q.X i), fun a ↦ a.1,
    fun a ↦ a.2.2.1, ?_, fun a ↦ ?_⟩⟩
  · refine J.superset_covering ?_ (q.coversTop U)
    intro W g hg
    obtain ⟨i, ⟨h⟩⟩ := (Sieve.mem_ofObjects_iff _ _).1 hg
    exact (Sieve.mem_ofArrows_iff _ _ g).mpr ⟨⟨W, i, g, h⟩, 𝟙 W, (Category.id_comp g).symm⟩
  · have := hq.isFinite_presentation a.2.1
    exact SheafOfModules.HasFiniteGlobalPresentation.of_presentation
      (DCAG.SheafOfModules.LocalKernel.presentationOver a.2.2.2 (q.presentation a.2.1))
      inferInstance

section Vanishing

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- A section of a sheaf of modules that is zero on a covering is zero. -/
theorem eq_zero_of_forall_mem_sieve (Q : SheafOfModules.{u} R) {V : C}
    (y : Q.val.obj (Opposite.op V)) {T : Sieve V} (hT : T ∈ J V)
    (h : ∀ ⦃W : C⦄ (f : W ⟶ V), T f → Q.val.map f.op y = 0) : y = 0 :=
  Q.isSheaf.isSeparated _ _ hT y 0 (fun W f hf ↦ by
    change Q.val.map f.op y = Q.val.map f.op 0
    rw [h f hf, map_zero])

/-- A morphism is zero if it kills the restrictions of each section to some covering. -/
theorem hom_eq_zero_of_forall_sieve {M Q : SheafOfModules.{u} R} (g : M ⟶ Q)
    (h : ∀ (V : C) (x : M.val.obj (Opposite.op V)), ∃ T : Sieve V, T ∈ J V ∧
      ∀ ⦃W : C⦄ (f : W ⟶ V), T f → g.val.app (Opposite.op W) (M.val.map f.op x) = 0) :
    g = 0 := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V ↦ ?_)
  ext x
  obtain ⟨T, hT, hx⟩ := h V.unop x
  exact (eq_zero_of_forall_mem_sieve Q _ hT fun W f hf ↦
    (PresheafOfModules.naturality_apply g.val f.op x).symm.trans (hx f hf)).trans rfl

/-- A morphism is zero if it is zero over the members of a covering of the final object. -/
theorem hom_eq_zero_of_coversTop {M Q : SheafOfModules.{u} R} (g : M ⟶ Q) {ι : Type*}
    {Y : ι → C} (hY : J.CoversTop Y)
    (h : ∀ (i : ι) ⦃W : C⦄ (_ : W ⟶ Y i), g.val.app (Opposite.op W) = 0) : g = 0 := by
  refine hom_eq_zero_of_forall_sieve g fun V x ↦ ⟨Sieve.ofObjects Y V, hY V, ?_⟩
  intro W f hf
  obtain ⟨i, ⟨a⟩⟩ := (Sieve.mem_ofObjects_iff _ _).1 hf
  exact congrArg (fun φ : M.val.obj (Opposite.op W) ⟶ Q.val.obj (Opposite.op W) ↦
    φ (M.val.map f.op x)) (h i a)

variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A morphism that kills generating sections is zero. -/
theorem eq_zero_of_generatingSections {N Q : SheafOfModules.{u} R} (σ : N.GeneratingSections)
    (h : N ⟶ Q) (hs : ∀ i, SheafOfModules.sectionsMap h (σ.s i) =
      SheafOfModules.sectionsMap (0 : N ⟶ Q) (σ.s i)) : h = 0 := by
  rw [← cancel_epi σ.π, comp_zero, ← comp_zero (f := σ.π) (Z := Q),
    SheafOfModules.GeneratingSections.π, SheafOfModules.freeHomEquiv_symm_comp,
    SheafOfModules.freeHomEquiv_symm_comp]
  exact congrArg _ (funext hs)

end Vanishing

end AlgebraicGeometry.Space.FpAssembly
