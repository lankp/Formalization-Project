/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CokernelFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Basic.Finite.Sum
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.RingedSite
import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective

/-!
# Cokernels of finite presentation

Let `φ : G ⟶ F` be a morphism of sheaves of modules on a ringed site.

## Main results

* `DCAG.SheafOfModules.LocalCokernel.isFinitePresentation_cokernel`: if `G` is of finite type and
  `F` of finite presentation, then the cokernel of `φ` is of finite presentation.

## References

* [Stacks Project, Tag 0H98](https://stacks.math.columbia.edu/tag/0H98)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w r

namespace DCAG.SheafOfModules.LocalCokernel

/-- A functor into sheaves of modules preserves finite limits if, after each evaluation functor
from the source, the evaluation functors of the target are computed by the source's. -/
private theorem preservesFiniteLimits_of_evaluation
    {C D : Type*} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{r}} {S : Sheaf K RingCat.{r}}
    (F : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S)
    (h : ∀ W, PreservesFiniteLimits (F ⋙ SheafOfModules.evaluation S W)) :
    PreservesFiniteLimits F := by
  refine ⟨fun K _ _ => ⟨fun {G} => ⟨fun {c} hc => ?_⟩⟩⟩
  refine ⟨isLimitOfReflects (SheafOfModules.forget S) ?_⟩
  apply PresheafOfModules.evaluationJointlyReflectsLimits
  intro W
  exact isLimitOfPreserves (F ⋙ SheafOfModules.evaluation S W) hc

/-- A functor between categories of sheaves of modules preserves epimorphisms if it preserves
locally surjective maps of underlying abelian sheaves. -/
private theorem preservesEpimorphisms_of_isLocallySurjective
    {C D : Type*} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{r}} {S : Sheaf K RingCat.{r}}
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
    (F : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S)
    (h : ∀ {A B : SheafOfModules.{w} R} (g : A ⟶ B),
      Presheaf.IsLocallySurjective J ((SheafOfModules.toSheaf R).map g).hom →
      Presheaf.IsLocallySurjective K ((SheafOfModules.toSheaf S).map (F.map g)).hom) :
    F.PreservesEpimorphisms := by
  refine ⟨fun {A B} g _ => ?_⟩
  have : Presheaf.IsLocallySurjective J ((SheafOfModules.toSheaf R).map g).hom :=
    DCAG.SheafOfModules.EpiMono.isLocallySurjective_of_epi g
  have := h g this
  have : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf S).map (F.map g)) :=
    (Sheaf.isLocallySurjective_sheafToPresheaf_map_iff _).2 this
  exact (SheafOfModules.toSheaf S).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

/-- Restriction of sheaves of modules along a morphism of the site preserves finite limits:
limits of sheaves of modules are computed objectwise, and restriction reindexes objects. -/
theorem overMap_preservesFiniteLimits
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {U V : C} (f : V ⟶ U) :
    PreservesFiniteLimits (SheafOfModules.overMap R f :
      SheafOfModules.{w} (R.over U) ⥤ SheafOfModules.{w} (R.over V)) := by
  exact preservesFiniteLimits_of_evaluation _ fun W => inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.evaluation (R.over U) (Opposite.op ((Over.map f).obj W.unop))))

/-- The restriction of sheaves of modules along a morphism of the site preserves epimorphisms. -/
theorem overMap_preservesEpimorphisms
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {U V : C} (f : V ⟶ U)
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (J.over U) AddCommGrpCat.{w}] :
    (SheafOfModules.overMap R f :
      SheafOfModules.{w} (R.over U) ⥤ SheafOfModules.{w} (R.over V)).PreservesEpimorphisms := by
  exact preservesEpimorphisms_of_isLocallySurjective _ fun g _ =>
    Presheaf.isLocallySurjective_whisker (J.over V) (J.over U)
    (Over.map f) ((SheafOfModules.toSheaf (R.over U)).map g).hom

/-- An additive functor between abelian categories which preserves finite limits and
epimorphisms preserves finite colimits. -/
theorem finiteColimits_of_finiteLimits_epi
    {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type w} [Category B] [Abelian B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [F.PreservesEpimorphisms] : PreservesFiniteColimits F := by
  apply (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).2
  intro S hS
  let : Epi S.g := hS.epi_g
  exact ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mp
    inferInstance S hS).1, inferInstance⟩

/-- Restriction of sheaves of modules along a morphism of the site preserves finite
colimits. -/
theorem overMap_preservesFiniteColimits
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {U V : C} (f : V ⟶ U)
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over V) AddCommGrpCat.{w}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (J.over V) AddCommGrpCat.{w}] :
    PreservesFiniteColimits (SheafOfModules.overMap R f :
      SheafOfModules.{w} (R.over U) ⥤ SheafOfModules.{w} (R.over V)) := by
  let F := SheafOfModules.overMap R f
  let : F.Additive := ⟨by intros; ext W; rfl⟩
  let : PreservesFiniteLimits F := overMap_preservesFiniteLimits f
  let : F.PreservesEpimorphisms := overMap_preservesEpimorphisms f
  exact finiteColimits_of_finiteLimits_epi F

/-- Restriction of sheaves of modules from the site to a slice preserves finite limits. -/
theorem overFunctor_preservesFiniteLimits
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{r}} (V : C) :
    PreservesFiniteLimits (SheafOfModules.overFunctor R V :
      SheafOfModules.{w} R ⥤ SheafOfModules.{w} (R.over V)) := by
  exact preservesFiniteLimits_of_evaluation _ fun W => inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.evaluation R (Opposite.op W.unop.left)))

/-- Restriction of sheaves of modules from the site to a slice preserves epimorphisms. -/
theorem overFunctor_preservesEpimorphisms
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{r}} (V : C)
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}] :
    (SheafOfModules.overFunctor R V :
      SheafOfModules.{w} R ⥤ SheafOfModules.{w} (R.over V)).PreservesEpimorphisms := by
  exact preservesEpimorphisms_of_isLocallySurjective _ fun g _ =>
    Presheaf.isLocallySurjective_whisker (J.over V) J
    (Over.forget V) ((SheafOfModules.toSheaf R).map g).hom

/-- Restriction of sheaves of modules from the site to a slice preserves finite colimits. -/
theorem overFunctor_preservesFiniteColimits
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{r}} (V : C)
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over V) AddCommGrpCat.{w}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (J.over V) AddCommGrpCat.{w}] :
    PreservesFiniteColimits (SheafOfModules.overFunctor R V :
      SheafOfModules.{w} R ⥤ SheafOfModules.{w} (R.over V)) := by
  let F := SheafOfModules.overFunctor R V
  let : F.Additive := ⟨by intros; ext W; rfl⟩
  let : PreservesFiniteLimits F := overFunctor_preservesFiniteLimits V
  let : F.PreservesEpimorphisms := overFunctor_preservesEpimorphisms V
  exact finiteColimits_of_finiteLimits_epi F

/-- The image of a presentation of a sheaf of modules under a functor preserving finite
colimits and taking the unit sheaf to the unit sheaf. -/
noncomputable def mapFinitePresentation
    {C D : Type*} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w}]
    {M : SheafOfModules.{w} R} (P : M.Presentation) [P.IsFinite]
    (T : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S)
    [PreservesFiniteColimits T] (η : SheafOfModules.unit S ≅ T.obj (SheafOfModules.unit R)) :
    (T.obj M).Presentation := by
  let eRel : SheafOfModules.free (R := S) P.relations.I ≅
      T.obj (SheafOfModules.free (R := R) P.relations.I) :=
    SheafOfModules.mapFreeIso T P.relations.I η
  let eGen : SheafOfModules.free (R := S) P.generators.I ≅
      T.obj (SheafOfModules.free (R := R) P.generators.I) :=
    SheafOfModules.mapFreeIso T P.generators.I η
  let rel : SheafOfModules.free (R := S) P.relations.I ⟶
      SheafOfModules.free (R := S) P.generators.I :=
    eRel.hom ≫ T.map ((SheafOfModules.freeHomEquiv _).symm P.relations.s) ≫
      T.map (kernel.ι P.generators.π) ≫ eGen.inv
  let gen : SheafOfModules.free (R := S) P.generators.I ⟶ T.obj M :=
    eGen.hom ≫ T.map P.generators.π
  have hrel : rel ≫ gen = 0 := by
    simp [rel, gen, ← Functor.map_comp, kernel.condition]
  have hcol : IsColimit (CokernelCofork.ofπ gen hrel) := by
    letI : PreservesColimit (parallelPair
        ((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫ kernel.ι P.generators.π) 0) T :=
      inferInstance
    refine IsColimit.equivOfNatIsoOfIso
      (parallelPairIsoMk eRel.symm eGen.symm (by simp [rel]) (by simp)) _ _ ?_
      (isColimitOfPreserves T P.isColimit)
    exact Cocone.ext (Iso.refl _) <| by
      rintro (_ | _) <;> simp [rel, gen, ← Functor.map_comp, kernel.condition]
  exact SheafOfModules.presentationOfIsCokernelFree rel gen hrel hcol

/-- The image of a finite presentation under such a functor is again finite. -/
theorem mapFinitePresentation_isFinite
    {C D : Type*} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w}]
    {M : SheafOfModules.{w} R} (P : M.Presentation) [P.IsFinite]
    (T : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S)
    [PreservesFiniteColimits T] (η : SheafOfModules.unit S ≅ T.obj (SheafOfModules.unit R)) :
    (mapFinitePresentation P T η).IsFinite :=
  ⟨⟨inferInstanceAs (Finite P.generators.I)⟩,
   ⟨inferInstanceAs (Finite P.relations.I)⟩⟩

/-- The image of a generating family of a sheaf of modules under a functor preserving finite
colimits and epimorphisms and taking the unit sheaf to the unit sheaf. -/
noncomputable def mapFiniteGeneratingSections
    {C D : Type*} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}}
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {M : SheafOfModules.{w} R} (σ : M.GeneratingSections) [σ.IsFiniteType]
    (T : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S)
    [PreservesFiniteColimits T] [T.PreservesEpimorphisms]
    (η : SheafOfModules.unit S ≅ T.obj (SheafOfModules.unit R)) :
    (T.obj M).GeneratingSections where
  I := σ.I
  s := (T.obj M).freeHomEquiv
    ((SheafOfModules.mapFreeIso T σ.I η).hom ≫ T.map σ.π)
  epi := by simp only [Equiv.symm_apply_apply]; infer_instance

/-- The image of a finite generating family under such a functor is again finite. -/
theorem mapFiniteGeneratingSections_isFiniteType
    {C D : Type*} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}}
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {M : SheafOfModules.{w} R} (σ : M.GeneratingSections) [σ.IsFiniteType]
    (T : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S)
    [PreservesFiniteColimits T] [T.PreservesEpimorphisms]
    (η : SheafOfModules.unit S ≅ T.obj (SheafOfModules.unit R)) :
    (mapFiniteGeneratingSections σ T η).IsFiniteType :=
  ⟨inferInstanceAs (Finite σ.I)⟩

/-- On a site with a terminal object, a section over that object is a global section. -/
noncomputable def sectionOfModuleAtTerminal
    {D : Type u} [Category.{v} D] {J : GrothendieckTopology D}
    {R : Sheaf J RingCat.{w}} {M : SheafOfModules.{w} R}
    (T : D) (hT : IsTerminal T)
    (x : ToType (M.val.obj (Opposite.op T))) : M.sections :=
  M.val.sectionsMk
    (fun Z => M.val.map (hT.from Z.unop).op x)
    (by
      intro X Y f
      have hc : f.unop ≫ hT.from X.unop = hT.from Y.unop :=
        hT.hom_ext _ _
      have hcomp : (hT.from X.unop).op ≫ f = (hT.from Y.unop).op := by
        apply Quiver.Hom.unop_inj
        simpa only [unop_comp, Quiver.Hom.unop_op] using hc
      rw [← M.val.map_comp_apply, hcomp])

/-- On a site with a terminal object `T`, a morphism from a free sheaf of modules to `B` lifts along
`p : A ⟶ B` if the values of its sections at `T` are images of sections of `A`. -/
private theorem exists_lift_of_forall_mem_range
    {D : Type u} [Category.{v} D] {J : GrothendieckTopology D} {R : Sheaf J RingCat.{w}}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : SheafOfModules.{w} R} {I : Type w} {T : D} (hT : IsTerminal T) (p : A ⟶ B)
    (f : SheafOfModules.free I ⟶ B)
    (h : ∀ i, ∃ y, p.val.app (Opposite.op T) y = (B.freeHomEquiv f i).val (Opposite.op T)) :
    ∃ ℓ : SheafOfModules.free I ⟶ A, ℓ ≫ p = f := by
  choose y hy using h
  refine ⟨A.freeHomEquiv.symm fun i ↦ sectionOfModuleAtTerminal T hT (y i),
    B.freeHomEquiv.injective (funext fun i ↦ PresheafOfModules.sections_ext _ _ fun Z ↦ ?_)⟩
  rw [SheafOfModules.freeHomEquiv_comp_apply, Equiv.apply_symm_apply]
  exact (PresheafOfModules.naturality_apply p.val (hT.from Z.unop).op (y i)).trans
    ((congrArg (B.val.map (hT.from Z.unop).op) (hy i)).trans
      (B.val.sections_property _ (hT.from Z.unop).op))

/-- The sections of the restriction to `V` of a morphism `h` from a free sheaf of modules are the
restrictions of the sections of `h`. -/
private theorem freeHomEquiv_mapFreeIso_hom_comp_map
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}} {U V : C}
    [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{w}]
    [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {N : SheafOfModules.{w} (R.over U)} {I : Type w} [Finite I] (g : V ⟶ U)
    [PreservesFiniteColimits (SheafOfModules.overMap R g)]
    (h : SheafOfModules.free I ⟶ N) (i : I) (W : (Over V)ᵒᵖ) :
    (((SheafOfModules.overMap R g).obj N).freeHomEquiv
      ((SheafOfModules.mapFreeIso (SheafOfModules.overMap R g) I
        (SheafOfModules.overMapUnitIso (R := R) g)).hom ≫
        (SheafOfModules.overMap R g).map h) i).val W =
      (N.freeHomEquiv h i).val (Opposite.op ((Over.map g).obj W.unop)) := by
  have key {D : Type (max u v)} [Category.{v} D] {K : GrothendieckTopology D}
      {S : Sheaf K RingCat.{w}}
      [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
      {M : SheafOfModules.{w} S} (f : SheafOfModules.free I ⟶ M) :
      M.freeHomEquiv f i = M.unitHomEquiv (SheafOfModules.ιFree i ≫ f) := by
    rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply, Equiv.apply_symm_apply]
  refine (congrArg (fun s : ((SheafOfModules.overMap R g).obj N).sections ↦ s.val W)
    ((key _).trans (congrArg (SheafOfModules.unitHomEquiv _)
      ((SheafOfModules.ιFree_mapFreeIso_hom_assoc _ _ _ _ _).trans
        (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm))))).trans ?_
  exact (SheafOfModules.unitHomEquiv_apply_coe _ _ _).trans
    (congrArg (fun s : N.sections ↦ s.val _) (key h).symm)

/-- If the `i`-th generator of `h : 𝒪^I ⟶ N` has a preimage under `e : 𝒪^K ⟶ N` over `V`, then so
has the `i`-th generator of the restriction of `h` to `V`. -/
private theorem exists_overMap_app_eq_freeHomEquiv
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {U V : C} (g : V ⟶ U)
    [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{w}]
    [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [PreservesFiniteColimits (SheafOfModules.overMap R g)]
    {N : SheafOfModules.{w} (R.over U)} {I K : Type w} [Finite I]
    (e : SheafOfModules.free K ⟶ N) (h : SheafOfModules.free I ⟶ N) (i : I)
    (x : (SheafOfModules.free (R := R.over U) K).val.obj (Opposite.op (Over.mk g)))
    (hx : e.val.app (Opposite.op (Over.mk g)) x =
      (N.freeHomEquiv h i).val (Opposite.op (Over.mk g))) :
    ∃ y, ((SheafOfModules.overMap R g).map e).val.app (Opposite.op (Over.mk (𝟙 V))) y =
      (((SheafOfModules.overMap R g).obj N).freeHomEquiv
        ((SheafOfModules.mapFreeIso (SheafOfModules.overMap R g) I
          (SheafOfModules.overMapUnitIso (R := R) g)).hom ≫ (SheafOfModules.overMap R g).map h)
        i).val (Opposite.op (Over.mk (𝟙 V))) := by
  let c : (Over.map g).obj (Over.mk (𝟙 V)) ⟶ Over.mk g := Over.homMk (𝟙 V)
  refine ⟨(SheafOfModules.free K).val.map c.op x, ?_⟩
  rw [freeHomEquiv_mapFreeIso_hom_comp_map]
  exact (PresheafOfModules.naturality_apply e.val c.op x).trans
    ((congrArg (N.val.map c.op) hx).trans (N.val.sections_property _ c.op))

/-- A morphism from a finite free sheaf of modules into the target of an epimorphism from a finite
free sheaf lifts through that epimorphism after restriction to the members of a covering sieve. -/
theorem exists_local_lift
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}}
    {U : C}
    [∀ V : C, HasWeakSheafify (J.over V) AddCommGrpCat.{w}]
    [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{w}]
    {N : SheafOfModules.{w} (R.over U)} {I K : Type w} [Finite I] [Finite K]
    (e : SheafOfModules.free K ⟶ N) [Epi e]
    (h : SheafOfModules.free I ⟶ N) :
    ∃ S : Sieve (Over.mk (𝟙 U)), S ∈ (J.over U) (Over.mk (𝟙 U)) ∧
      ∀ {V : C} (g : V ⟶ U)
        [PreservesFiniteColimits (SheafOfModules.overMap R g)],
        S.arrows (Over.homMk (U := Over.mk g) (V := Over.mk (𝟙 U)) g (by simp)) →
        ∃ ℓ : SheafOfModules.free (R := R.over V) I ⟶
            SheafOfModules.free (R := R.over V) K,
          ℓ ≫ (SheafOfModules.mapFreeIso (SheafOfModules.overMap R g) K
              (SheafOfModules.overMapUnitIso (R := R) g)).hom ≫
              (SheafOfModules.overMap R g).map e =
            (SheafOfModules.mapFreeIso (SheafOfModules.overMap R g) I
              (SheafOfModules.overMapUnitIso (R := R) g)).hom ≫
              (SheafOfModules.overMap R g).map h := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let m := (PresheafOfModules.toPresheaf (R.over U).obj).map e.val
  have : Presheaf.IsLocallySurjective (J.over U) m :=
    DCAG.SheafOfModules.EpiMono.isLocallySurjective_of_epi e
  let S (i : I) := Presheaf.imageSieve m (U := Over.mk (𝟙 U))
    ((N.freeHomEquiv h i).val (Opposite.op (Over.mk (𝟙 U))))
  refine ⟨Finset.univ.inf S, Finset.inf_induction ((J.over U).top_mem _)
    (fun _ h₁ _ h₂ ↦ (J.over U).intersection_covering h₁ h₂)
    fun i _ ↦ Presheaf.imageSieve_mem (J.over U) m _, fun {V} g _ hg ↦ ?_⟩
  let T := SheafOfModules.overMap R g
  let η := SheafOfModules.overMapUnitIso (R := R) g
  have hlift (i : I) : ∃ y, (T.map e).val.app (Opposite.op (Over.mk (𝟙 V))) y =
      ((T.obj N).freeHomEquiv ((SheafOfModules.mapFreeIso T I η).hom ≫ T.map h) i).val
        (Opposite.op (Over.mk (𝟙 V))) := by
    obtain ⟨x, hx⟩ := (Finset.inf_le (Finset.mem_univ i) : Finset.univ.inf S ≤ S i) _ hg
    exact exists_overMap_app_eq_freeHomEquiv g e h i x (hx.trans (N.val.sections_property _ _))
  obtain ⟨ℓ, hℓ⟩ := exists_lift_of_forall_mem_range Over.mkIdTerminal (T.map e) _ hlift
  exact ⟨ℓ ≫ (SheafOfModules.mapFreeIso T K η).inv, by
    rw [Category.assoc, Iso.inv_hom_id_assoc, hℓ]⟩

/-- Let `π` be a cokernel of `rel`, `σ` an epimorphism onto the source of `φ`, and `lift` a morphism
with `lift ≫ π = σ ≫ φ`. Then `π ≫ cokernel.π φ` is a cokernel of `coprod.desc rel lift`. -/
private noncomputable def isColimitCokernelCoforkCoprodDesc {A : Type*} [Category* A]
    [HasZeroMorphisms A] {K L P F G : A} {rel : K ⟶ P} {π : P ⟶ F} {h : rel ≫ π = 0}
    (hP : IsColimit (CokernelCofork.ofπ π h)) (φ : G ⟶ F) [HasCokernel φ] (σ : L ⟶ G) [Epi σ]
    (lift : L ⟶ P) (hlift : lift ≫ π = σ ≫ φ) [HasBinaryCoproduct K L]
    (w : coprod.desc rel lift ≫ π ≫ cokernel.π φ = 0) :
    IsColimit (CokernelCofork.ofπ (π ≫ cokernel.π φ) w) :=
  have : Epi π := epi_of_isColimit_cofork hP
  CokernelCofork.IsColimit.ofπ' _ w fun k hk ↦ by
    have hrel : rel ≫ k = 0 := by
      rw [← coprod.inl_desc_assoc rel lift k, hk, comp_zero]
    have hliftk : lift ≫ k = 0 := by
      rw [← coprod.inr_desc_assoc rel lift k, hk, comp_zero]
    let z : F ⟶ _ := hP.desc (CokernelCofork.ofπ k hrel)
    have hz : π ≫ z = k := hP.fac _ WalkingParallelPair.one
    have hφ : φ ≫ z = 0 := by
      rw [← cancel_epi σ, ← Category.assoc, ← hlift, Category.assoc, hz, hliftk, comp_zero]
    exact ⟨cokernel.desc φ z hφ, by rw [Category.assoc, cokernel.π_desc, hz]⟩

/-- The cokernel of `φ` has a finite presentation if `F` has a finite presentation, `G` a finite
family of generators, and the images of these lift to the generators of `F`. -/
theorem finitePresentation_cokernel_of_presentation_of_lift
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {F G : SheafOfModules.{w} R} (φ : G ⟶ F)
    (P : F.Presentation) [P.IsFinite]
    (σ : G.GeneratingSections) [σ.IsFiniteType]
    (lift : SheafOfModules.free σ.I ⟶ SheafOfModules.free P.generators.I)
    (hlift : lift ≫ P.generators.π = σ.π ≫ φ) :
    ∃ T : (cokernel φ).Presentation, T.IsFinite := by
  let : HasSheafify J AddCommGrpCat.{w} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let rel : SheafOfModules.free P.relations.I ⟶ SheafOfModules.free P.generators.I :=
    (SheafOfModules.freeHomEquiv _).symm P.relations.s ≫ kernel.ι P.generators.π
  let e := SheafOfModules.freeSumIso (R := R) P.relations.I σ.I
  have h : rel ≫ P.generators.π = 0 := by simp [rel, Category.assoc]
  have hP : IsColimit (CokernelCofork.ofπ (f := rel) P.generators.π h) := by
    simpa [rel, SheafOfModules.GeneratingSections.π, Category.assoc] using P.isColimit
  have hdesc : coprod.desc rel lift ≫ P.generators.π ≫ cokernel.π φ = 0 := by
    ext
    · rw [coprod.inl_desc_assoc, reassoc_of% h, zero_comp, comp_zero]
    · rw [coprod.inr_desc_assoc, reassoc_of% hlift, cokernel.condition, comp_zero, comp_zero]
  have : Epi σ.π := σ.epi
  have hf : (e.inv ≫ coprod.desc rel lift) ≫ P.generators.π ≫ cokernel.π φ = 0 := by
    rw [Category.assoc, hdesc, comp_zero]
  have hc : IsColimit (CokernelCofork.ofπ (P.generators.π ≫ cokernel.π φ) hf) :=
    isCokernelEpiComp (isColimitCokernelCoforkCoprodDesc hP φ σ.π lift hlift hdesc) e.inv rfl
  exact ⟨SheafOfModules.presentationOfIsCokernelFree _ _ hf hc,
    ⟨⟨inferInstanceAs (Finite P.generators.I)⟩, ⟨inferInstanceAs (Finite (P.relations.I ⊕ σ.I))⟩⟩⟩

/-- A finite presentation of a restriction to a slice restricts further along any morphism of
the site. -/
theorem exists_finitePresentation_overMap
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}}
    [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{w}]
    [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (F : SheafOfModules.{w} R) {U V : C} (f : V ⟶ U)
    (P : (F.over U).Presentation) [P.IsFinite] :
    ∃ Q : (F.over V).Presentation, Q.IsFinite := by
  let T := SheafOfModules.overMap R f
  let : PreservesFiniteColimits T := overMap_preservesFiniteColimits f
  let Q := mapFinitePresentation P T (SheafOfModules.overMapUnitIso f)
  let : Q.IsFinite := mapFinitePresentation_isFinite P T _
  exact ⟨Q.ofIsIso ((SheafOfModules.overFunctorMap R f).app F).hom, inferInstance⟩

/-- A finite generating family of a restriction to a slice restricts further along any
morphism of the site. -/
theorem exists_finiteGeneratingSections_overMap
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}}
    [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{w}]
    [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (G : SheafOfModules.{w} R) {U V : C} (f : V ⟶ U)
    (σ : (G.over U).GeneratingSections) [σ.IsFiniteType] :
    ∃ τ : (G.over V).GeneratingSections, τ.IsFiniteType := by
  let T := SheafOfModules.overMap R f
  let : PreservesFiniteColimits T := overMap_preservesFiniteColimits f
  let : T.PreservesEpimorphisms := overMap_preservesEpimorphisms f
  let τ := mapFiniteGeneratingSections σ T (SheafOfModules.overMapUnitIso f)
  let : τ.IsFiniteType := mapFiniteGeneratingSections_isFiniteType σ T _
  exact ⟨τ.ofEpi ((SheafOfModules.overFunctorMap R f).app G).hom, inferInstance⟩

/-- If `F` has a finite presentation and `G` finitely many generators over an object, then the
cokernel of `φ` has a finite presentation over the members of a covering sieve. -/
theorem exists_cover_finitePresentation_cokernel
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}}
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{w}]
    [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {F G : SheafOfModules.{w} R} (φ : G ⟶ F) (U : C)
    (P : (F.over U).Presentation) [P.IsFinite]
    (σ : (G.over U).GeneratingSections) [σ.IsFiniteType] :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      ∃ Q : ((cokernel φ).over V).Presentation, Q.IsFinite := by
  obtain ⟨S, hS, hLift⟩ := exists_local_lift P.generators.π (σ.π ≫ φ.over U)
  refine ⟨Sieve.overEquiv (Over.mk (𝟙 U)) S, hS, fun V f hf ↦ ?_⟩
  let T := SheafOfModules.overMap R f
  let : PreservesFiniteColimits T := overMap_preservesFiniteColimits f
  let : T.PreservesEpimorphisms := overMap_preservesEpimorphisms f
  have hf' : S (Over.homMk (U := Over.mk f) (V := Over.mk (𝟙 U)) f (by simp)) := by
    simpa using (Sieve.overEquiv_symm_iff ((Sieve.overEquiv (Over.mk (𝟙 U))) S)
      (Over.homMk (U := Over.mk f) (V := Over.mk (𝟙 U)) f (by simp))).2 hf
  obtain ⟨ℓ, hℓ⟩ := hLift f hf'
  let Q := mapFinitePresentation P T (SheafOfModules.overMapUnitIso f)
  let τ := mapFiniteGeneratingSections σ T (SheafOfModules.overMapUnitIso f)
  let : Q.IsFinite := mapFinitePresentation_isFinite P T _
  let : τ.IsFiniteType := mapFiniteGeneratingSections_isFiniteType σ T _
  have hℓ' : ℓ ≫ Q.generators.π = τ.π ≫ T.map (φ.over U) := by
    dsimp only [Q, τ, mapFinitePresentation, mapFiniteGeneratingSections,
      SheafOfModules.presentationOfIsCokernelFree,
      SheafOfModules.generatorsOfIsCokernelFree, SheafOfModules.GeneratingSections.π]
    simpa only [Equiv.symm_apply_apply, Functor.map_comp, Category.assoc] using hℓ
  obtain ⟨Q', hQ'⟩ := finitePresentation_cokernel_of_presentation_of_lift
    (T.map (φ.over U)) Q τ ℓ hℓ'
  let : Q'.IsFinite := hQ'
  let e : cokernel (T.map (φ.over U)) ≅ cokernel (φ.over V) :=
    cokernel.mapIso _ _ ((SheafOfModules.overFunctorMap R f).app G)
      ((SheafOfModules.overFunctorMap R f).app F)
      ((SheafOfModules.overFunctorMap R f).hom.naturality φ)
  let : PreservesFiniteColimits (SheafOfModules.overFunctor R V) :=
    overFunctor_preservesFiniteColimits V
  let e' : cokernel (φ.over V) ≅ (cokernel φ).over V :=
    asIso (cokernelComparison φ (SheafOfModules.overFunctor R V))
  exact ⟨Q'.ofIsIso (e ≪≫ e').hom, inferInstance⟩

/-- If `F` has a finite presentation over `U` and `G` is of finite type, then the objects over which
the cokernel of `φ` has a finite presentation cover `U`. -/
private theorem ofObjects_presentation_cokernel_mem
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : C, HasSheafify (J.over U) AddCommGrpCat.{w}]
    [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {F G : SheafOfModules.{w} R} (φ : G ⟶ F) (qG : G.LocalGeneratorsData) [qG.IsFiniteType]
    (U : C) (P : (F.over U).Presentation) [P.IsFinite] :
    Sieve.ofObjects (Subtype.val :
      {U : C | ∃ P : ((cokernel φ).over U).Presentation, P.IsFinite} → C) U ∈ J U := by
  refine J.transitive (qG.coversTop U) _ fun V f ⟨j, ⟨g⟩⟩ ↦ ?_
  obtain ⟨P', _⟩ := exists_finitePresentation_overMap F f P
  have := SheafOfModules.LocalGeneratorsData.IsFiniteType.isFiniteType (p := qG) j
  obtain ⟨σ, _⟩ := exists_finiteGeneratingSections_overMap G g (qG.generators j)
  obtain ⟨S, hS, hfin⟩ := exists_cover_finitePresentation_cokernel φ V P' σ
  exact J.superset_covering (fun W a ha => ⟨⟨W, hfin a ha⟩, ⟨𝟙 W⟩⟩) hS

attribute [-instance] AlgebraicGeometry.SheafOfModules.instAbelianSheafOfModules in
/-- The cokernel of a morphism from a sheaf of modules of finite type to one of finite presentation
is of finite presentation. -/
@[stacks 0H98, instance]
theorem isFinitePresentation_cokernel
    (X : AlgebraicGeometry.RingedSite.{u, v, w})
    [HasWeakSheafify X.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{w}]
    [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {F G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)} (φ : G ⟶ F)
    [F.IsFinitePresentation] [G.IsFiniteType] :
    (cokernel φ).IsFinitePresentation := by
  classical
  let : HasSheafify X.J AddCommGrpCat.{w} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let : ∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w} :=
    fun _ => AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  obtain ⟨qF, hqF⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData F
  let : qF.IsFinitePresentation := hqF
  obtain ⟨qG, hqG⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData G
  let : qG.IsFiniteType := hqG
  refine ⟨{ I := {U : X.C | ∃ P : ((cokernel φ).over U).Presentation, P.IsFinite}
            X := Subtype.val
            coversTop := fun U ↦ X.J.transitive (qF.coversTop U) _ fun V f ⟨i, ⟨g⟩⟩ ↦ ?_
            presentation i := i.property.choose },
    ⟨fun i => i.property.choose_spec⟩⟩
  obtain ⟨P, _⟩ := exists_finitePresentation_overMap F g (qF.presentation i)
  exact ofObjects_presentation_cokernel_mem φ qG V P

end DCAG.SheafOfModules.LocalCokernel

end
