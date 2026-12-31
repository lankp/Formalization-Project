/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/QuasiCoherenceOnAChaoticSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.ModulesOnSites.QcohRestrictEquiv.IsoLocality

/-!
# Quasi-coherent sheaves of modules for the chaotic topology

Let `C` be a category with the chaotic topology, for which every presheaf is a sheaf, and `R` a
sheaf of rings on `C`. A sheaf of modules `F` is quasi-coherent if and only if `F(U)` is
`F(V) ⊗_{R(V)} R(U)` for every morphism `U ⟶ V` of `C`. The rings need not be commutative, so this
is stated as a universal property. Every slice of `C` has a terminal object, and over it such a
module has a presentation by its sections and their relations.

## Main definitions

* `CategoryTheory.Functor.IsUniversalArrow`: a universal morphism from an object to a functor.
* `DCAG.ModulesOnACategory.chaoticSheafPresheafEquivalence`: sheaves of modules are presheaves of
  modules.

## Main results

* `DCAG.ModulesOnACategory.isQuasicoherentOnSite_iff_isUniversalArrow`: the criterion.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v r m t w

namespace CategoryTheory.Functor

variable {D : Type*} [Category D] {E : Type*} [Category E]

/-- A morphism `g : X ⟶ G Y` is universal if every morphism `X ⟶ G Z` is `g` followed by `G f` for a
unique `f : Y ⟶ Z`. -/
def IsUniversalArrow (G : E ⥤ D) {X : D} {Y : E} (g : X ⟶ G.obj Y) : Prop :=
  ∀ Z : E, Function.Bijective (fun f : Y ⟶ Z ↦ g ≫ G.map f)

/-- Let `L` be left adjoint to `G`. A morphism `X ⟶ G Y` is universal if and only if its transpose
`L X ⟶ Y` is an isomorphism. -/
theorem isUniversalArrow_iff_isIso {L : D ⥤ E} {G : E ⥤ D} (adj : L ⊣ G) {X : D} {Y : E}
    (g : X ⟶ G.obj Y) :
    G.IsUniversalArrow g ↔ IsIso ((adj.homEquiv X Y).symm g) := by
  rw [isIso_iff_coyoneda_map_bijective]
  refine forall_congr' fun Z ↦ ?_
  rw [← Equiv.comp_bijective (e := adj.homEquiv X Z)]
  apply Iff.of_eq
  congr 1
  funext f
  simp [Adjunction.homEquiv_naturality_right]

/-- A morphism that is isomorphic to a universal one is universal. -/
theorem IsUniversalArrow.of_iso {G : E ⥤ D} {X X' : D} {Y Y' : E} {g : X ⟶ G.obj Y}
    {g' : X' ⟶ G.obj Y'} (eX : X ≅ X') (eY : Y ≅ Y')
    (he : g ≫ G.map eY.hom = eX.hom ≫ g') (h : G.IsUniversalArrow g) :
    G.IsUniversalArrow g' := by
  intro Z
  have hh := (Iso.homCongr eX (Iso.refl (G.obj Z))).bijective.comp
    ((h Z).comp (Iso.homCongr eY.symm (Iso.refl Z)).bijective)
  convert hh using 1
  funext f
  simp only [Function.comp_def, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
    Category.comp_id, Functor.map_comp]
  rw [← Category.assoc g, he]
  simp

end CategoryTheory.Functor

namespace DCAG.ModulesOnACategory

section Transport

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- The restriction map `F(V) ⟶ F(U)` is universal among the `R(V)`-linear maps from `F(V)` to
`R(U)`-modules: `F(U)` is `F(V) ⊗_{R(V)} R(U)`. -/
private def IsBaseChanged {U V : Cᵒᵖ} (a : V ⟶ U) (F : SheafOfModules.{t} R) : Prop :=
  (ModuleCat.restrictScalars.{t} (R.obj.map a).hom).IsUniversalArrow (F.val.map a)

/-- Forgetting the sheaf condition preserves zero morphisms. -/
private instance preservesZeroForget :
    (SheafOfModules.forget.{t} R).PreservesZeroMorphisms :=
  ⟨fun _ _ ↦ rfl⟩

/-- Sections of a composite of morphisms of sheaves of modules. -/
private theorem comp_val_app {F G H : SheafOfModules.{t} R} (φ : F ⟶ G) (ψ : G ⟶ H) (X : Cᵒᵖ) :
    (φ ≫ ψ).val.app X = φ.val.app X ≫ ψ.val.app X := rfl

/-- Sections of the zero morphism of sheaves of modules. -/
private theorem zero_val_app (F G : SheafOfModules.{t} R) (X : Cᵒᵖ) :
    (0 : F ⟶ G).val.app X = 0 := rfl

/-- A sheaf of modules whose sections are in the universe of global presentations is isomorphic to
its lift to this universe. -/
private noncomputable def uliftForPresentationIsoSelf.{u', v', r', m'} {C : Type u'}
    [Category.{v'} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r'}}
    (G : SheafOfModules.{max u' v' r' m'} R) :
    G ≅ SheafOfModules.uliftForPresentation.{u', v', r', max u' v' r' m', max u' v' r'} G :=
  (SheafOfModules.fullyFaithfulForget R).preimageIso
    (PresheafOfModules.isoMk (fun X ↦ (ULift.moduleEquiv
      (R := R.obj.obj X) (M := G.val.obj X)).symm.toModuleIso) fun _ _ _ ↦ by ext; rfl)

/-- Restricting to a slice of the site does not change the base-change condition. -/
private theorem isBaseChanged_over_iff {W : C} {U V : (Over W)ᵒᵖ} (a : V ⟶ U)
    (F : SheafOfModules.{t} R) :
    IsBaseChanged a (F.over W) ↔ IsBaseChanged ((Over.forget W).op.map a) F := Iff.rfl

variable {U V : Cᵒᵖ} (a : V ⟶ U)

/-- The base-change condition, spelled out. -/
private theorem isBaseChanged_mk {F : SheafOfModules.{t} R}
    (hinj : ∀ (Z : ModuleCat.{t} (R.obj.obj U)) (g₁ g₂ : F.val.obj U ⟶ Z),
      F.val.map a ≫ (ModuleCat.restrictScalars (R.obj.map a).hom).map g₁ =
        F.val.map a ≫ (ModuleCat.restrictScalars (R.obj.map a).hom).map g₂ → g₁ = g₂)
    (hsurj : ∀ (Z : ModuleCat.{t} (R.obj.obj U))
      (y : F.val.obj V ⟶ (ModuleCat.restrictScalars (R.obj.map a).hom).obj Z),
      ∃ g : F.val.obj U ⟶ Z,
        F.val.map a ≫ (ModuleCat.restrictScalars (R.obj.map a).hom).map g = y) :
    IsBaseChanged a F :=
  fun Z ↦ ⟨fun g₁ g₂ h ↦ hinj Z g₁ g₂ h, fun y ↦ hsurj Z y⟩

/-- Cancellation half of the base-change condition. -/
private theorem eq_of_isBaseChanged {F : SheafOfModules.{t} R} (h : IsBaseChanged a F)
    {Z : ModuleCat.{t} (R.obj.obj U)} {g₁ g₂ : F.val.obj U ⟶ Z}
    (hg : F.val.map a ≫ (ModuleCat.restrictScalars (R.obj.map a).hom).map g₁ =
      F.val.map a ≫ (ModuleCat.restrictScalars (R.obj.map a).hom).map g₂) : g₁ = g₂ :=
  (h Z).1 hg

/-- Existence half of the base-change condition. -/
private theorem exists_of_isBaseChanged {F : SheafOfModules.{t} R} (h : IsBaseChanged a F)
    {Z : ModuleCat.{t} (R.obj.obj U)}
    (y : F.val.obj V ⟶ (ModuleCat.restrictScalars (R.obj.map a).hom).obj Z) :
    ∃ g : F.val.obj U ⟶ Z,
      F.val.map a ≫ (ModuleCat.restrictScalars (R.obj.map a).hom).map g = y :=
  (h Z).2 y

/-- Moving a morphism of sheaves of modules across a restriction map. -/
private theorem restrictScalars_map_comp {F G : SheafOfModules.{t} R} (φ : F ⟶ G)
    (Z : ModuleCat.{t} (R.obj.obj U)) (g : G.val.obj U ⟶ Z) :
    F.val.map a ≫ (ModuleCat.restrictScalars (R.obj.map a).hom).map (φ.val.app U ≫ g) =
      φ.val.app V ≫ (G.val.map a ≫
        (ModuleCat.restrictScalars (R.obj.map a).hom).map g) := by
  rw [Functor.map_comp, ← Category.assoc, φ.val.naturality a, Category.assoc]

/-- The base-change condition is invariant under isomorphism. -/
private theorem isBaseChanged_of_iso {F G : SheafOfModules.{t} R} (e : F ≅ G)
    (h : IsBaseChanged a F) : IsBaseChanged a G :=
  Functor.IsUniversalArrow.of_iso
    ((PresheafOfModules.evaluation R.obj V).mapIso ((SheafOfModules.forget R).mapIso e))
    ((PresheafOfModules.evaluation R.obj U).mapIso ((SheafOfModules.forget R).mapIso e))
    (e.hom.val.naturality a) h

/-- Let the restriction maps of `F` and `G` along `a : V ⟶ U` be base change maps. A morphism
`F ⟶ G` that is an isomorphism over `V` is one over `U`. -/
private theorem isIso_app_of_isBaseChanged {F G : SheafOfModules.{t} R} (φ : F ⟶ G)
    (hF : IsBaseChanged a F) (hG : IsBaseChanged a G) (hV : IsIso (φ.val.app V)) :
    IsIso (φ.val.app U) := by
  refine isIso_of_coyoneda_map_bijective _ fun Z ↦ ?_
  have hpre : ∀ W : ModuleCat.{t} (R.obj.obj V),
      Function.Bijective (fun y : G.val.obj V ⟶ W ↦ φ.val.app V ≫ y) := by
    intro W
    refine ⟨fun y₁ y₂ hy ↦ ?_, fun z ↦ ⟨inv (φ.val.app V) ≫ z, by simp⟩⟩
    simpa using congrArg (fun k ↦ inv (φ.val.app V) ≫ k) hy
  rw [← (hF Z).of_comp_iff' (fun x : G.val.obj U ⟶ Z ↦ φ.val.app U ≫ x)]
  have hcomp : (fun g : F.val.obj U ⟶ Z ↦ F.val.map a ≫
        (ModuleCat.restrictScalars (R.obj.map a).hom).map g) ∘
        (fun x : G.val.obj U ⟶ Z ↦ φ.val.app U ≫ x) =
      (fun y : G.val.obj V ⟶ (ModuleCat.restrictScalars (R.obj.map a).hom).obj Z ↦
        φ.val.app V ≫ y) ∘
        (fun g : G.val.obj U ⟶ Z ↦ G.val.map a ≫
          (ModuleCat.restrictScalars (R.obj.map a).hom).map g) :=
    funext fun x ↦ restrictScalars_map_comp a φ Z x
  rw [hcomp]
  exact (hpre _).comp (hG Z)

/-- The base change condition passes to coproducts that evaluation over `U` and `V` preserves. -/
private theorem isBaseChanged_of_cofan {I : Type w} {A P : SheafOfModules.{t} R}
    (ι : I → (A ⟶ P))
    (hU : IsColimit (Cofan.mk (P.val.obj U) (fun i ↦ (ι i).val.app U)))
    (hV : IsColimit (Cofan.mk (P.val.obj V) (fun i ↦ (ι i).val.app V)))
    (hA : IsBaseChanged a A) : IsBaseChanged a P := by
  refine isBaseChanged_mk a (fun Z g₁ g₂ hg ↦ ?_) (fun Z y ↦ ?_)
  · refine Cofan.IsColimit.hom_ext hU _ _ fun i ↦ ?_
    simp only [cofan_mk_inj]
    refine eq_of_isBaseChanged a hA ?_
    rw [restrictScalars_map_comp a (ι i) Z g₁, restrictScalars_map_comp a (ι i) Z g₂, hg]
  · choose g hg using fun i ↦ exists_of_isBaseChanged a hA ((ι i).val.app V ≫ y)
    refine ⟨Cofan.IsColimit.desc hU g, Cofan.IsColimit.hom_ext hV _ _ fun i ↦ ?_⟩
    simp only [cofan_mk_inj]
    have hfac : (ι i).val.app U ≫ Cofan.IsColimit.desc hU g = g i := by
      simpa only [cofan_mk_inj] using Cofan.IsColimit.fac hU g i
    rw [← restrictScalars_map_comp a (ι i) Z (Cofan.IsColimit.desc hU g), hfac, hg i]

/-- The base change condition passes to cokernels that evaluation over `U` and `V` preserves. -/
private theorem isBaseChanged_of_cokernel {Q P N : SheafOfModules.{t} R}
    {q : Q ⟶ P} {p : P ⟶ N}
    {hzU : q.val.app U ≫ p.val.app U = 0} {hzV : q.val.app V ≫ p.val.app V = 0}
    (hU : IsColimit (CokernelCofork.ofπ (f := q.val.app U) (p.val.app U) hzU))
    (hV : IsColimit (CokernelCofork.ofπ (f := q.val.app V) (p.val.app V) hzV))
    (hQ : IsBaseChanged a Q) (hP : IsBaseChanged a P) : IsBaseChanged a N := by
  refine isBaseChanged_mk a (fun Z g₁ g₂ hg ↦ ?_) (fun Z y ↦ ?_)
  · refine Cofork.IsColimit.hom_ext hU ?_
    simp only [Cofork.π_ofπ]
    refine eq_of_isBaseChanged a hP ?_
    rw [restrictScalars_map_comp a p Z g₁, restrictScalars_map_comp a p Z g₂, hg]
  · obtain ⟨g, hg⟩ := exists_of_isBaseChanged a hP (p.val.app V ≫ y)
    have hq : q.val.app U ≫ g = 0 := by
      refine eq_of_isBaseChanged a hQ ?_
      rw [restrictScalars_map_comp a q Z g, hg, ← Category.assoc, hzV, zero_comp,
        Functor.map_zero, comp_zero]
    refine ⟨hU.desc (CokernelCofork.ofπ g hq), Cofork.IsColimit.hom_ext hV ?_⟩
    have hfac : p.val.app U ≫ hU.desc (CokernelCofork.ofπ g hq) = g := by
      simpa only [Cofork.π_ofπ] using Cofork.IsColimit.π_desc (t := CokernelCofork.ofπ g hq) hU
    simp only [Cofork.π_ofπ]
    rw [← restrictScalars_map_comp a p Z (hU.desc (CokernelCofork.ofπ g hq)), hfac, hg]

end Transport

section Chaotic

variable {C : Type u} [Category.{v} C]

/-- For the chaotic topology sheaves of modules are the same as presheaves of modules. -/
def chaoticSheafPresheafEquivalence (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r}) :
    SheafOfModules.{m} R ≌ PresheafOfModules.{m} R.obj where
  functor := SheafOfModules.forget R
  inverse.obj P := ⟨P, Presheaf.isSheaf_bot P.presheaf⟩
  inverse.map f := ⟨f⟩
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) (by
    intro X Y f
    apply SheafOfModules.hom_ext
    rfl)
  counitIso := NatIso.ofComponents (fun P ↦ Iso.refl P) (by
    intro X Y f
    rfl)

/-- For the chaotic topology the functor from sheaves of modules to presheaves of modules is an
equivalence. -/
private instance isEquivalenceForget (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r}) :
    (SheafOfModules.forget.{t} R).IsEquivalence :=
  (chaoticSheafPresheafEquivalence R).isEquivalence_functor

/-- On a category with the chaotic topology, sheaves of modules have all colimits. -/
private instance hasColimitsSheafOfModules
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r}) :
    HasColimitsOfSize.{t, t} (SheafOfModules.{t} R) :=
  Adjunction.has_colimits_of_equivalence (SheafOfModules.forget.{t} R)

/-- Evaluation of sheaves of modules over an object of a category with the chaotic
topology. -/
private noncomputable abbrev sectionsOver.{u', v', r', t'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (X : Cᵒᵖ) :
    SheafOfModules.{t'} R ⥤ ModuleCat.{t'} (R.obj.obj X) :=
  SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.obj X

/-- Evaluation of sheaves of modules on a category with the chaotic topology turns a coproduct
cofan into a coproduct cofan of modules. -/
private noncomputable def isColimitCofanSections.{u', v', r', t'} {C : Type u'}
    [Category.{v'} C] (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (X : Cᵒᵖ)
    {I : Type t'} {A P : SheafOfModules.{t'} R} (ι : I → (A ⟶ P))
    (h : IsColimit (Cofan.mk P ι)) :
    IsColimit (Cofan.mk (P.val.obj X) (fun i ↦ (ι i).val.app X)) :=
  (Cofan.isColimitMapCoconeEquiv (sectionsOver.{u', v', r', t'} R X) _ (Cofan.mk P ι)).toFun
    (isColimitOfPreserves (sectionsOver.{u', v', r', t'} R X) h)

/-- Evaluation of sheaves of modules on a category with the chaotic topology turns a cokernel
cofork into a cokernel cofork of modules. -/
private noncomputable def isColimitCokernelCoforkSections.{u', v', r', t'} {C : Type u'}
    [Category.{v'} C] (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (X : Cᵒᵖ)
    {Q P N : SheafOfModules.{t'} R} {q : Q ⟶ P} {p : P ⟶ N} (hqp : q ≫ p = 0)
    (h : IsColimit (CokernelCofork.ofπ p hqp)) :
    IsColimit (CokernelCofork.ofπ (f := q.val.app X) (p.val.app X)
      (show q.val.app X ≫ p.val.app X = 0 by
        rw [← comp_val_app, hqp, zero_val_app])) :=
  CokernelCofork.mapIsColimit (CokernelCofork.ofπ p hqp) h
    (sectionsOver.{u', v', r', t'} R X)

/-- The base-change condition passes to a coproduct of copies of a sheaf of modules satisfying it,
on a category with the chaotic topology. -/
private theorem isBaseChanged_of_isColimit_cofan
    {R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r}} {U V : Cᵒᵖ} (a : V ⟶ U) {I : Type t}
    {A P : SheafOfModules.{t} R} (ι : I → (A ⟶ P))
    (hP : IsColimit (Cofan.mk P ι)) (hA : IsBaseChanged a A) : IsBaseChanged a P :=
  isBaseChanged_of_cofan a ι (isColimitCofanSections R U ι hP)
    (isColimitCofanSections R V ι hP) hA

/-- The base-change condition passes to a cokernel of sheaves of modules, on a category with the
chaotic topology. -/
private theorem isBaseChanged_of_isColimit_cokernelCofork
    {R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r}} {U V : Cᵒᵖ} (a : V ⟶ U)
    {Q P N : SheafOfModules.{t} R} {q : Q ⟶ P} {p : P ⟶ N} (hqp : q ≫ p = 0)
    (h : IsColimit (CokernelCofork.ofπ p hqp)) (hQ : IsBaseChanged a Q) (hP : IsBaseChanged a P) :
    IsBaseChanged a N :=
  isBaseChanged_of_cokernel a (isColimitCokernelCoforkSections R U hqp h)
    (isColimitCokernelCoforkSections R V hqp h) hQ hP

/-- Every slice of a category with the chaotic topology again carries the chaotic
topology. -/
private theorem over_bot (X : C) : (⊥ : GrothendieckTopology C).over X = ⊥ := by
  apply GrothendieckTopology.ext
  funext Y
  ext S
  simp [GrothendieckTopology.mem_over_iff]

/-- A member of a covering for the chaotic topology has a section. -/
private theorem exists_section_of_bot_cover {X : C} {I : Type*} (V : I → C)
    (f : ∀ i, V i ⟶ X) (hc : Sieve.ofArrows V f ∈ (⊥ : GrothendieckTopology C) X) :
    ∃ i, ∃ s : X ⟶ V i, s ≫ f i = 𝟙 X := by
  rw [GrothendieckTopology.bot_covering] at hc
  have hid : Sieve.ofArrows V f (𝟙 X) := by rw [hc]; simp
  obtain ⟨i, s, hs⟩ := (Sieve.mem_ofArrows_iff V f (𝟙 X)).mp hid
  exact ⟨i, s, hs.symm⟩

end Chaotic

section FreeOne

/-- The free sheaf of modules of rank one, with the sections `ULift (R(X))` over `X`. -/
private noncomputable abbrev freeOne.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) :
    SheafOfModules.{max u' v' r' m'} R where
  val :=
    { obj := fun X ↦ ModuleCat.of (R.obj.obj X) (ULift.{max u' v' r' m'} (R.obj.obj X))
      map := fun {X Y} f ↦ ModuleCat.ofHom
        (Y := (ModuleCat.restrictScalars (R.obj.map f).hom).obj
          (ModuleCat.of (R.obj.obj Y) (ULift.{max u' v' r' m'} (R.obj.obj Y))))
        { toFun := fun c ↦ ULift.up ((R.obj.map f).hom c.down)
          map_add' := fun c d ↦ ULift.ext (map_add (R.obj.map f).hom c.down d.down)
          map_smul' := fun s c ↦ ULift.ext (map_mul (R.obj.map f).hom s c.down) }
      map_id := fun X ↦ by ext c; exact congrArg ULift.up (by simp)
      map_comp := fun f g ↦ by
        ext c
        exact congrArg ULift.up (by rw [R.obj.map_comp]; rfl) }
  isSheaf := Presheaf.isSheaf_bot _

/-- The morphism out of the free sheaf of modules of rank one determined by a section of the
target. -/
private noncomputable def freeOneHom.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (X : Cᵒᵖ)
    {Z : ModuleCat.{max u' v' r' m'} (R.obj.obj X)} (z : Z) :
    (freeOne.{u', v', r', m'} R).val.obj X ⟶ Z :=
  ModuleCat.ofHom
    { toFun := fun c ↦ c.down • z
      map_add' := fun c d ↦ add_smul c.down d.down z
      map_smul' := fun s c ↦ by
        change (s * c.down) • z = s • c.down • z
        exact mul_smul _ _ _ }

/-- `freeOneHom` sends the canonical generator to the given section. -/
private theorem freeOneHom_gen.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (X : Cᵒᵖ)
    {Z : ModuleCat.{max u' v' r' m'} (R.obj.obj X)} (z : Z) :
    (freeOneHom.{u', v', r', m'} R X z).hom (ULift.up (1 : R.obj.obj X)) = z := by
  change (1 : R.obj.obj X) • z = z
  exact one_smul _ _

/-- Two morphisms out of the free sheaf of modules of rank one agree as soon as they agree on
the canonical generator. -/
private theorem freeOne_hom_ext.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (X : Cᵒᵖ)
    {Z : ModuleCat.{max u' v' r' m'} (R.obj.obj X)}
    {g₁ g₂ : (freeOne.{u', v', r', m'} R).val.obj X ⟶ Z}
    (h : g₁.hom (ULift.up (1 : R.obj.obj X)) = g₂.hom (ULift.up (1 : R.obj.obj X))) :
    g₁ = g₂ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun ⟨s⟩ ↦ ?_)
  change g₁.hom (ULift.up s) = g₂.hom (ULift.up s)
  have hs : (ULift.up s : ULift.{max u' v' r' m'} (R.obj.obj X)) =
      s • ULift.up (1 : R.obj.obj X) := ULift.ext (by simp)
  rw [hs, map_smul, map_smul, h]

/-- Postcomposition evaluated at the canonical generator. -/
private theorem freeOne_comp_gen.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (X : Cᵒᵖ)
    {Z W : ModuleCat.{max u' v' r' m'} (R.obj.obj X)}
    (g : (freeOne.{u', v', r', m'} R).val.obj X ⟶ Z) (k : Z ⟶ W) :
    (g ≫ k).hom (ULift.up (1 : R.obj.obj X)) =
      k.hom (g.hom (ULift.up (1 : R.obj.obj X))) := rfl

/-- The restriction map of the free sheaf of modules of rank one carries the canonical
generator to the canonical generator. -/
private theorem freeOne_restriction_gen.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) {U V : Cᵒᵖ} (a : V ⟶ U)
    {Z : ModuleCat.{max u' v' r' m'} (R.obj.obj U)}
    (g : (freeOne.{u', v', r', m'} R).val.obj U ⟶ Z) :
    ((freeOne.{u', v', r', m'} R).val.map a ≫
        (ModuleCat.restrictScalars (R.obj.map a).hom).map g).hom
        (ULift.up (1 : R.obj.obj V)) =
      g.hom (ULift.up (1 : R.obj.obj U)) := by
  change g.hom (ULift.up ((R.obj.map a).hom 1)) = g.hom (ULift.up 1)
  rw [map_one]

/-- The restriction maps of the free sheaf of modules of rank one are base-change maps. -/
private theorem isBaseChanged_freeOne.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) {U V : Cᵒᵖ} (a : V ⟶ U) :
    IsBaseChanged a (freeOne.{u', v', r', m'} R) := by
  refine isBaseChanged_mk a (fun Z g₁ g₂ hg ↦ ?_) (fun Z y ↦ ?_)
  · refine freeOne_hom_ext.{u', v', r', m'} R U ?_
    rw [← freeOne_restriction_gen.{u', v', r', m'} R a g₁,
      ← freeOne_restriction_gen.{u', v', r', m'} R a g₂, hg]
  · obtain ⟨z, hz⟩ : ∃ z : (Z : Type (max u' v' r' m')),
        y.hom (ULift.up (1 : R.obj.obj V)) = z := ⟨_, rfl⟩
    refine ⟨freeOneHom.{u', v', r', m'} R U z, ?_⟩
    refine freeOne_hom_ext.{u', v', r', m'} R V ?_
    rw [freeOne_restriction_gen.{u', v', r', m'} R a, freeOneHom_gen]
    exact hz.symm

end FreeOne

section Generators

/-- The restriction to `Y` of a section over a terminal object. -/
private noncomputable def terminalRestrict.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R) (x : G.val.obj (Opposite.op T)) (Y : Cᵒᵖ) :
    (G.val.obj Y : Type (max u' v' r' m')) := (G.val.map (hT.from Y.unop).op).hom x

/-- The restrictions of a section over a terminal object are compatible. -/
private theorem map_terminalRestrict.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R) (x : G.val.obj (Opposite.op T))
    {Y Z : Cᵒᵖ} (f : Y ⟶ Z) :
    (G.val.map f).hom (terminalRestrict.{u', v', r', m'} R T hT G x Y) =
      terminalRestrict.{u', v', r', m'} R T hT G x Z :=
  (G.val.map_comp_apply (hT.from Y.unop).op f x).symm.trans
    (G.val.congr_map_apply (Quiver.Hom.unop_inj (hT.hom_ext _ _)) x)

/-- The restriction of a section over a terminal object to that object is the section. -/
private theorem terminalRestrict_self.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R) (x : G.val.obj (Opposite.op T)) :
    terminalRestrict.{u', v', r', m'} R T hT G x (Opposite.op T) = x := by
  refine (G.val.congr_map_apply (show (hT.from (Opposite.op T).unop).op =
    𝟙 (Opposite.op T) from Quiver.Hom.unop_inj (hT.hom_ext _ _)) x).trans ?_
  exact congr($(G.val.map_id _) x)

/-- The morphism out of the free sheaf of modules of rank one determined by a section over a
terminal object: it sends the canonical generator to the restrictions of that section. -/
private noncomputable def generatorHom.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R) (x : G.val.obj (Opposite.op T)) :
    freeOne.{u', v', r', m'} R ⟶ G where
  val :=
    { app := fun Y ↦ freeOneHom.{u', v', r', m'} R Y
        (terminalRestrict.{u', v', r', m'} R T hT G x Y)
      naturality := by
        intro Y Z f
        refine freeOne_hom_ext.{u', v', r', m'} R Y ?_
        rw [freeOne_restriction_gen.{u', v', r', m'} R f,
          freeOneHom_gen.{u', v', r', m'},
          freeOne_comp_gen.{u', v', r', m'}, freeOneHom_gen.{u', v', r', m'}]
        exact (map_terminalRestrict.{u', v', r', m'} R T hT G x f).symm }

/-- The value of `generatorHom` at the canonical generator over an object. -/
private theorem generatorHom_val_app_gen.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R) (x : G.val.obj (Opposite.op T)) (Y : Cᵒᵖ) :
    ((generatorHom.{u', v', r', m'} R T hT G x).val.app Y).hom
        (ULift.up (1 : R.obj.obj Y)) =
      terminalRestrict.{u', v', r', m'} R T hT G x Y :=
  freeOneHom_gen.{u', v', r', m'} R Y _

/-- `generatorHom` sends the canonical generator over the terminal object to the given
section. -/
private theorem generatorHom_gen.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R) (x : G.val.obj (Opposite.op T)) :
    ((generatorHom.{u', v', r', m'} R T hT G x).val.app (Opposite.op T)).hom
      (ULift.up (1 : R.obj.obj (Opposite.op T))) = x :=
  (generatorHom_val_app_gen.{u', v', r', m'} R T hT G x _).trans
    (terminalRestrict_self.{u', v', r', m'} R T hT G x)

/-- `generatorHom` is natural in the target. -/
private theorem generatorHom_comp.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    {G G' : SheafOfModules.{max u' v' r' m'} R} (x : G.val.obj (Opposite.op T)) (φ : G ⟶ G') :
    generatorHom.{u', v', r', m'} R T hT G x ≫ φ =
      generatorHom.{u', v', r', m'} R T hT G'
        ((φ.val.app (Opposite.op T)).hom x) := by
  refine SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun Y ↦ ?_)
  refine freeOne_hom_ext.{u', v', r', m'} R Y ?_
  rw [comp_val_app, freeOne_comp_gen.{u', v', r', m'},
    generatorHom_val_app_gen.{u', v', r', m'}, generatorHom_val_app_gen.{u', v', r', m'}]
  exact PresheafOfModules.naturality_apply φ.val _ x

/-- `generatorHom` at the zero section is the zero morphism. -/
private theorem generatorHom_zero.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R) :
    generatorHom.{u', v', r', m'} R T hT G 0 = 0 := by
  refine SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun Y ↦ ?_)
  refine freeOne_hom_ext.{u', v', r', m'} R Y ?_
  exact (generatorHom_val_app_gen.{u', v', r', m'} R T hT G 0 Y).trans (map_zero _)

end Generators

section Presentation

/-- The free sheaf of modules on the sections of `G` over the terminal object `T`. -/
private noncomputable abbrev genObj.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C)
    (G : SheafOfModules.{max u' v' r' m'} R) : SheafOfModules.{max u' v' r' m'} R :=
  ∐ fun _ : (G.val.obj (Opposite.op T) : Type (max u' v' r' m')) ↦ freeOne.{u', v', r', m'} R

/-- The map to `G` from the free sheaf of modules on its sections over the terminal object. -/
private noncomputable def genMap.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R) : genObj.{u', v', r', m'} R T G ⟶ G :=
  Sigma.desc fun x ↦ generatorHom.{u', v', r', m'} R T hT G x

/-- `genMap` restricted to the summand at the index `x` is `generatorHom` at `x`. -/
private theorem ι_comp_genMap.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R)
    (x : (G.val.obj (Opposite.op T) : Type (max u' v' r' m'))) :
    Sigma.ι (fun _ : (G.val.obj (Opposite.op T) : Type (max u' v' r' m')) ↦
        freeOne.{u', v', r', m'} R) x ≫ genMap.{u', v', r', m'} R T hT G =
      generatorHom.{u', v', r', m'} R T hT G x :=
  Sigma.ι_comp_desc _ _

/-- The presentation map sends the canonical generator at the index `x` to `x`. -/
private theorem genMap_apply_gen.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R)
    (x : (G.val.obj (Opposite.op T) : Type (max u' v' r' m'))) :
    ((genMap.{u', v', r', m'} R T hT G).val.app (Opposite.op T)).hom
      (((Sigma.ι (fun _ : (G.val.obj (Opposite.op T) : Type (max u' v' r' m')) ↦
          freeOne.{u', v', r', m'} R) x).val.app (Opposite.op T)).hom
        (ULift.up (1 : R.obj.obj (Opposite.op T)))) = x := by
  rw [← freeOne_comp_gen.{u', v', r', m'}, ← comp_val_app, ι_comp_genMap]
  exact generatorHom_gen.{u', v', r', m'} R T hT G x

/-- The relations: the sections over the terminal object of the free sheaf of modules on the
generators that go to zero in `G`. -/
private abbrev relIdx.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R) : Type (max u' v' r' m') :=
  {x : ((genObj.{u', v', r', m'} R T G).val.obj (Opposite.op T) :
      Type (max u' v' r' m')) //
    ((genMap.{u', v', r', m'} R T hT G).val.app (Opposite.op T)).hom x = 0}

/-- The free sheaf of modules on the relations. -/
private noncomputable abbrev relObj.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R) : SheafOfModules.{max u' v' r' m'} R :=
  ∐ fun _ : relIdx.{u', v', r', m'} R T hT G ↦ freeOne.{u', v', r', m'} R

/-- The map from the free sheaf of modules on the relations to the one on the generators. -/
private noncomputable def relMap.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R) :
    relObj.{u', v', r', m'} R T hT G ⟶ genObj.{u', v', r', m'} R T G :=
  Sigma.desc fun x ↦
    generatorHom.{u', v', r', m'} R T hT (genObj.{u', v', r', m'} R T G) x.1

/-- `relMap` restricted to the summand at the index `x` is `generatorHom` at `x`. -/
private theorem ι_comp_relMap.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R) (x : relIdx.{u', v', r', m'} R T hT G) :
    Sigma.ι (fun _ : relIdx.{u', v', r', m'} R T hT G ↦ freeOne.{u', v', r', m'} R) x ≫
        relMap.{u', v', r', m'} R T hT G =
      generatorHom.{u', v', r', m'} R T hT (genObj.{u', v', r', m'} R T G) x.1 :=
  Sigma.ι_comp_desc _ _

/-- The relation map sends the canonical generator at the index `x` to `x`. -/
private theorem relMap_apply_gen.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R) (x : relIdx.{u', v', r', m'} R T hT G) :
    ((relMap.{u', v', r', m'} R T hT G).val.app (Opposite.op T)).hom
      (((Sigma.ι (fun _ : relIdx.{u', v', r', m'} R T hT G ↦
          freeOne.{u', v', r', m'} R) x).val.app (Opposite.op T)).hom
        (ULift.up (1 : R.obj.obj (Opposite.op T)))) = x.1 := by
  rw [← freeOne_comp_gen.{u', v', r', m'}, ← comp_val_app, ι_comp_relMap]
  exact generatorHom_gen.{u', v', r', m'} R T hT _ x.1

/-- The relations are killed by the presentation map. -/
private theorem relMap_comp_genMap.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    (R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}) (T : C) (hT : IsTerminal T)
    (G : SheafOfModules.{max u' v' r' m'} R) :
    relMap.{u', v', r', m'} R T hT G ≫ genMap.{u', v', r', m'} R T hT G = 0 := by
  refine Sigma.hom_ext _ _ fun x ↦ ?_
  rw [← Category.assoc, ι_comp_relMap, comp_zero, generatorHom_comp, x.2, generatorHom_zero]

end Presentation

section Criterion

/-- The restriction maps of a sheaf of modules with a global presentation are base change maps. -/
private theorem isBaseChanged_of_hasGlobalPresentation.{u', v', r', m'} {C : Type u'}
    [Category.{v'} C] {J : GrothendieckTopology C} (hJ : J = ⊥) {R : Sheaf J RingCat.{r'}}
    (G : SheafOfModules.{max u' v' r' m'} R) (hG : G.HasGlobalPresentation)
    {U V : Cᵒᵖ} (a : V ⟶ U) : IsBaseChanged a G := by
  subst hJ
  obtain ⟨I, K, P, Q, ι, κ, ⟨hP⟩, ⟨hQ⟩, q, b, hqb, ⟨hc⟩⟩ := hG
  have hA := isBaseChanged_freeOne.{u', v', r', m'} R a
  have hPbc : IsBaseChanged a P :=
    isBaseChanged_of_isColimit_cofan a ι hP hA
  have hQbc : IsBaseChanged a Q :=
    isBaseChanged_of_isColimit_cofan a κ hQ hA
  have hlift : IsBaseChanged a
      (SheafOfModules.uliftForPresentation.{u', v', r', max u' v' r' m', max u' v' r'} G) :=
    isBaseChanged_of_isColimit_cokernelCofork a hqb hc hQbc hPbc
  exact isBaseChanged_of_iso a
    (uliftForPresentationIsoSelf.{u', v', r', m'} G).symm hlift

/-- Over the terminal object the relations are the kernel of the map from the generators. -/
private theorem exact_relMap_genMap.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    {R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}}
    (T : C) (hT : IsTerminal T) (G : SheafOfModules.{max u' v' r' m'} R) :
    Function.Exact ((relMap.{u', v', r', m'} R T hT G).val.app (Opposite.op T)).hom
      ((genMap.{u', v', r', m'} R T hT G).val.app (Opposite.op T)).hom := by
  refine fun x ↦ ⟨fun hx ↦ ⟨_, relMap_apply_gen.{u', v', r', m'} R T hT G ⟨x, hx⟩⟩, ?_⟩
  rintro ⟨y, rfl⟩
  exact congrArg (fun φ ↦ (φ.val.app (Opposite.op T)).hom y)
    (relMap_comp_genMap.{u', v', r', m'} R T hT G)

/-- The map to `G` from the cokernel of the relations is an isomorphism over the terminal object. -/
private theorem isIso_cokernelDesc_app_terminal.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    {R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}}
    (T : C) (hT : IsTerminal T) (G : SheafOfModules.{max u' v' r' m'} R) :
    IsIso ((cokernel.desc _ (genMap.{u', v', r', m'} R T hT G)
      (relMap_comp_genMap.{u', v', r', m'} R T hT G)).val.app (Opposite.op T)) := by
  have hc := isColimitCokernelCoforkSections R (Opposite.op T)
    (cokernel.condition (relMap.{u', v', r', m'} R T hT G))
    (cokernelIsCokernel (relMap.{u', v', r', m'} R T hT G))
  have hG := ModuleCat.isColimitCokernelCofork
    ((sectionsOver.{u', v', r', max u' v' r' m'} R (Opposite.op T)).map
      (relMap.{u', v', r', m'} R T hT G))
    ((sectionsOver.{u', v', r', max u' v' r' m'} R (Opposite.op T)).map
      (genMap.{u', v', r', m'} R T hT G)) (exact_relMap_genMap.{u', v', r', m'} T hT G)
      fun x ↦ ⟨_, genMap_apply_gen.{u', v', r', m'} R T hT G x⟩
  have h : (cokernel.desc _ (genMap.{u', v', r', m'} R T hT G)
      (relMap_comp_genMap.{u', v', r', m'} R T hT G)).val.app (Opposite.op T) =
        (hc.coconePointUniqueUpToIso hG).hom := by
    refine Cofork.IsColimit.hom_ext hc ?_
    simp only [Cofork.π_ofπ]
    rw [← comp_val_app, cokernel.π_desc]
    exact (hc.comp_coconePointUniqueUpToIso_hom hG WalkingParallelPair.one).symm
  rw [h]
  exact (hc.coconePointUniqueUpToIso hG).isIso_hom

/-- If the restriction maps of `G` from the terminal object are base change maps, then `G` is the
cokernel of the relations. -/
private theorem isIso_cokernelDesc.{u', v', r', m'} {C : Type u'} [Category.{v'} C]
    {R : Sheaf (⊥ : GrothendieckTopology C) RingCat.{r'}}
    (T : C) (hT : IsTerminal T) (G : SheafOfModules.{max u' v' r' m'} R)
    (hG : ∀ W : C, IsBaseChanged (hT.from W).op G) :
    IsIso (cokernel.desc _ (genMap.{u', v', r', m'} R T hT G)
      (relMap_comp_genMap.{u', v', r', m'} R T hT G)) := by
  refine DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_of_isIso_val_app _ fun ⟨W⟩ ↦ ?_
  have hA := isBaseChanged_freeOne.{u', v', r', m'} R (hT.from W).op
  refine isIso_app_of_isBaseChanged (hT.from W).op _ ?_ (hG W)
    (isIso_cokernelDesc_app_terminal.{u', v', r', m'} T hT G)
  exact isBaseChanged_of_isColimit_cokernelCofork _ (cokernel.condition _)
    (cokernelIsCokernel (relMap.{u', v', r', m'} R T hT G))
    (isBaseChanged_of_isColimit_cofan _ (Sigma.ι _) (coproductIsCoproduct _) hA)
    (isBaseChanged_of_isColimit_cofan _ (Sigma.ι _) (coproductIsCoproduct _) hA)

/-- If the restriction maps of `G` from the terminal object are base change maps, then `G` has a
global presentation. -/
private theorem hasGlobalPresentation_of_isBaseChanged.{u', v', r', m'} {C : Type u'}
    [Category.{v'} C] {J : GrothendieckTopology C} (hJ : J = ⊥) {R : Sheaf J RingCat.{r'}}
    (T : C) (hT : IsTerminal T) (G : SheafOfModules.{max u' v' r' m'} R)
    (hG : ∀ W : C, IsBaseChanged (hT.from W).op G) : G.HasGlobalPresentation := by
  subst hJ
  have hz := relMap_comp_genMap.{u', v', r', m'} R T hT G
  have := isIso_cokernelDesc.{u', v', r', m'} T hT G hG
  have hc : IsColimit (CokernelCofork.ofπ (genMap.{u', v', r', m'} R T hT G) hz) :=
    (cokernelIsCokernel (relMap.{u', v', r', m'} R T hT G)).ofIsoColimit
      (Cofork.ext (asIso (cokernel.desc _ (genMap.{u', v', r', m'} R T hT G) hz))
        (cokernel.π_desc _ _ hz))
  have hz' : relMap.{u', v', r', m'} R T hT G ≫ (genMap.{u', v', r', m'} R T hT G ≫
      (uliftForPresentationIsoSelf.{u', v', r', m'} G).hom) = 0 := by
    rw [← Category.assoc, hz, zero_comp]
  exact ⟨_, _, _, _, Sigma.ι _, Sigma.ι _, ⟨coproductIsCoproduct _⟩, ⟨coproductIsCoproduct _⟩, _,
    genMap.{u', v', r', m'} R T hT G ≫ (uliftForPresentationIsoSelf.{u', v', r', m'} G).hom, hz',
    ⟨hc.ofIsoColimit (Cofork.ext (uliftForPresentationIsoSelf.{u', v', r', m'} G) rfl)⟩⟩

/-- A sheaf of modules `F` on a category with the chaotic topology is quasi-coherent if and only if
for every `a : V ⟶ U` in `Cᵒᵖ` the map `F(V) ⟶ F(U)` is universal among the `R(V)`-linear maps from
`F(V)` to `R(U)`-modules. -/
theorem isQuasicoherentOnSite_iff_isUniversalArrow.{u', v', r', m'} {C : Type u'}
    [Category.{v'} C] {J : GrothendieckTopology C} (hJ : J = ⊥) {R : Sheaf J RingCat.{r'}}
    (F : SheafOfModules.{max u' v' r' m'} R) :
    F.IsQuasicoherentOnSite ↔
      ∀ {U V : Cᵒᵖ} (a : V ⟶ U),
        (ModuleCat.restrictScalars (R.obj.map a).hom).IsUniversalArrow (F.val.map a) := by
  subst hJ
  constructor
  · intro hF U V a
    obtain ⟨I, W, p, hcover, hpres⟩ := hF.locally_hasGlobalPresentation V.unop
    obtain ⟨i, s, -⟩ := exists_section_of_bot_cover W p hcover
    exact (isBaseChanged_over_iff
      (Over.homMk (U := (Over.mk (a.unop ≫ s) : Over (W i))) (V := Over.mk s)
        a.unop rfl).op F).mp
      (isBaseChanged_of_hasGlobalPresentation.{max u' v', v', r', m'}
        (over_bot (W i)) (F.over (W i)) (hpres i) _)
  · intro h
    refine ⟨fun W ↦ ⟨PUnit.{max u' v' + 1}, fun _ ↦ W, fun _ ↦ 𝟙 W, ?_, fun _ ↦ ?_⟩⟩
    · rw [GrothendieckTopology.bot_covering]
      exact top_unique fun Y f _ ↦ (Sieve.mem_ofArrows_iff _ _ _).mpr ⟨PUnit.unit, f, by simp⟩
    · exact hasGlobalPresentation_of_isBaseChanged.{max u' v', v', r', m'}
        (over_bot W) (Over.mk (𝟙 W)) Over.mkIdTerminal (F.over W) fun Y ↦
          (isBaseChanged_over_iff (Over.mkIdTerminal.from Y).op F).mpr
            (h ((Over.mkIdTerminal.from Y).left).op)

end Criterion

end DCAG.ModulesOnACategory

end
