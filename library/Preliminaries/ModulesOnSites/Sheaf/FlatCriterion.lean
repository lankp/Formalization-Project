/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FlatEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.FlatEquivalenceConverse
import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit

/-!
# Relations between sections of a flat sheaf of modules

Let `F` be a sheaf of modules on a ringed site.

## Main results

* `DCAG.SheafOfModules.hasLocalSingleRelationFactorizations_of_isFlat`: if `F` is flat, then every
  relation `∑ᵢ aᵢ • sᵢ = 0` between sections of `F` factors locally through a finite free module.

## References

* [Stacks Project, Tag 08FC](https://stacks.math.columbia.edu/tag/08FC)
* [Stacks Project, Tag 04VX](https://stacks.math.columbia.edu/tag/04VX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace DCAG.SheafOfModules

section Helper

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- If `u ≫ e = e' ≫ w` with `e'` and `w` locally injective, then `u` is locally injective. -/
private theorem isLocallyInjective_of_comp_eq_comp
    {F₁ F₂ F₃ F₄ : Cᵒᵖ ⥤ AddCommGrpCat.{max v w}} (u : F₁ ⟶ F₂) (e : F₂ ⟶ F₄) (e' : F₁ ⟶ F₃)
    (w : F₃ ⟶ F₄) (h : u ≫ e = e' ≫ w) (h₁ : Presheaf.IsLocallyInjective J e')
    (h₂ : Presheaf.IsLocallyInjective J w) : Presheaf.IsLocallyInjective J u :=
  have := h₁
  have := h₂
  Presheaf.isLocallyInjective_of_isLocallyInjective_fac J h

end Helper

section Spelling

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{max v w} RingCat.{max v w})]

/-- The identity morphism from `ringPresheaf O.obj` to the underlying presheaf of
`commRingSheafToRingSheaf O`. -/
noncomputable def ringUnit (O : Sheaf J CommRingCat.{max v w}) :
    ringPresheaf O.obj ⟶ (commRingSheafToRingSheaf O).obj :=
  𝟙 _

variable (O : Sheaf J CommRingCat.{max v w})

/-- The identity `DCAG.SheafOfModules.ringUnit` is locally injective. -/
instance isLocallyInjective_ringUnit : Presheaf.IsLocallyInjective J (ringUnit O) :=
  Presheaf.isLocallyInjective_of_injective J _ (fun _ _ _ h ↦ h)

/-- The identity `DCAG.SheafOfModules.ringUnit` is locally surjective. -/
instance isLocallySurjective_ringUnit : Presheaf.IsLocallySurjective J (ringUnit O) :=
  Presheaf.isLocallySurjective_of_surjective J _ (fun _ x ↦ ⟨x, rfl⟩)

/-- The right adjoint of sheafification acts on morphisms by taking the underlying morphism of
presheaves of modules. -/
lemma shfRightR_map_eq
    {M N : _root_.SheafOfModules.{max v w} (commRingSheafToRingSheaf O)} (u : M ⟶ N) :
    (_root_.SheafOfModules.forget (commRingSheafToRingSheaf O) ⋙
      PresheafOfModules.restrictScalars (ringUnit O)).map u = u.val := by
  apply PresheafOfModules.hom_ext
  intro X
  rfl

variable [J.WEqualsLocallyBijective AddCommGrpCat.{max v w}]
  [HasSheafify J AddCommGrpCat.{max v w}]

/-- The sheafification of presheaves of modules over `ringPresheaf O.obj`. -/
noncomputable abbrev shfR :
    PresheafOfModules.{max v w} (ringPresheaf O.obj) ⥤
      _root_.SheafOfModules.{max v w} (commRingSheafToRingSheaf O) :=
  PresheafOfModules.sheafification (ringUnit O)

/-- The right adjoint of `DCAG.SheafOfModules.shfR`. -/
noncomputable abbrev shfRightR :
    _root_.SheafOfModules.{max v w} (commRingSheafToRingSheaf O) ⥤
      PresheafOfModules.{max v w} (ringPresheaf O.obj) :=
  _root_.SheafOfModules.forget (commRingSheafToRingSheaf O) ⋙
    PresheafOfModules.restrictScalars (ringUnit O)

/-- The adjunction between sheafification and the forgetful functor to presheaves of modules over
`ringPresheaf O.obj`. -/
noncomputable abbrev shfAdjR : shfR O ⊣ shfRightR O :=
  PresheafOfModules.sheafificationAdjunction (ringUnit O)

variable {O}

/-- The unit of `DCAG.SheafOfModules.shfAdjR` is locally injective. -/
instance isLocallyInjective_shfAdjR_unit
    (P : PresheafOfModules.{max v w} (ringPresheaf O.obj)) :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf _).map ((shfAdjR O).unit.app P)) :=
  inferInstanceAs (Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J P.presheaf))

/-- The unit of `DCAG.SheafOfModules.shfAdjR` is locally surjective. -/
instance isLocallySurjective_shfAdjR_unit
    (P : PresheafOfModules.{max v w} (ringPresheaf O.obj)) :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf _).map ((shfAdjR O).unit.app P)) :=
  inferInstanceAs (Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P.presheaf))

/-- The presheaf of modules over `ringPresheaf O.obj` of a sheaf of modules. -/
noncomputable abbrev valR (F : _root_.SheafOfModules.{max v w} (commRingSheafToRingSheaf O)) :
    PresheafOfModules.{max v w} (ringPresheaf O.obj) :=
  F.val

/-- A morphism of presheaves of modules whose sheafification is a monomorphism is locally
injective. -/
lemma isLocallyInjective_of_mono_shfR_map
    {P Q : PresheafOfModules.{max v w} (ringPresheaf O.obj)} (u : P ⟶ Q)
    (hu : Mono ((shfR O).map u)) :
    Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map u) := by
  have h1 : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf _).map ((shfRightR O).map ((shfR O).map u))) :=
    Presheaf.isLocallyInjective_of_injective _ _
      (fun X ↦ DCAG.SheafOfModules.injective_app_of_mono ((shfR O).map u) X)
  refine isLocallyInjective_of_comp_eq_comp J _
    ((PresheafOfModules.toPresheaf _).map ((shfAdjR O).unit.app Q)) _ _ ?_
    (isLocallyInjective_shfAdjR_unit P) h1
  simp only [← Functor.map_comp]
  exact congrArg _ ((shfAdjR O).unit.naturality u)

end Spelling

section Flat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{max v w} RingCat.{max v w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max v w}]
  [HasSheafify J AddCommGrpCat.{max v w}]
  {O : Sheaf J CommRingCat.{max v w}}

/-- Tensoring the unit of the sheafification adjunction by a sheaf of modules gives a locally
injective morphism. -/
lemma isLocallyInjective_tensorRight_map_shfAdjR_unit
    (F : _root_.SheafOfModules.{max v w} (commRingSheafToRingSheaf O))
    (P : PresheafOfModules.{max v w} (ringPresheaf O.obj)) :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf _).map
        ((tensorRightOf O F).map ((shfAdjR O).unit.app P))) :=
  DCAG.isLocallyInjective_tensorRight_map (O := O.obj)
    (R := commRingSheafToRingSheaf O) (ringUnit O) F.val ((shfAdjR O).unit.app P)

/-- Tensoring with a flat sheaf of modules takes a locally injective morphism of presheaves of
modules to a locally injective morphism. -/
lemma isLocallyInjective_tensorRight_map_of_isFlat
    {F : _root_.SheafOfModules.{max v w} (commRingSheafToRingSheaf O)}
    (hF : AlgebraicGeometry.SheafOfModules.IsFlat F)
    {P Q : PresheafOfModules.{max v w} (ringPresheaf O.obj)} (u : P ⟶ Q)
    (hu : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map u)) :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf _).map ((tensorRightOf O F).map u)) := by
  have hu' : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (commRingSheafToRingSheaf O).obj).map u) := hu
  have hmonoshf : Mono ((shfR O).map u) :=
    mono_shf_map_of_isLocallyInjective (R := commRingSheafToRingSheaf O) u
  have hmono : Mono ((shfR O).map
      ((tensorRightOf O F).map ((shfR O).map u).val)) :=
    mono_shf_map_tensorRightOf_map_val hF ((shfR O).map u)
  have h1 := isLocallyInjective_of_mono_shfR_map
    ((tensorRightOf O F).map ((shfR O).map u).val) hmono
  have h2 := isLocallyInjective_tensorRight_map_shfAdjR_unit F P
  have hnat : u ≫ (shfAdjR O).unit.app Q
      = (shfAdjR O).unit.app P ≫ ((shfR O).map u).val := by
    have h : u ≫ (shfAdjR O).unit.app Q
        = (shfAdjR O).unit.app P ≫ (shfRightR O).map ((shfR O).map u) :=
      (shfAdjR O).unit.naturality u
    rw [shfRightR_map_eq] at h
    exact h
  refine isLocallyInjective_of_comp_eq_comp J _
    ((PresheafOfModules.toPresheaf _).map ((tensorRightOf O F).map ((shfAdjR O).unit.app Q)))
    _ _ ?_ h2 h1
  simp only [← Functor.map_comp, hnat]
  exact (congrArg _ (Functor.map_comp _ _ _)).trans (Functor.map_comp _ _ _)

end Flat


section Element

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{max v w} RingCat.{max v w})]
  {O : Sheaf J CommRingCat.{max v w}}

/-- The relation element: the sum `∑ relGen a (𝟙 U) i ⊗ s i` inside the objectwise tensor
product of the relation subpresheaf with `F`. -/
noncomputable def relElt {U : C} {n : ℕ} (a : Fin n → (ringPresheaf O.obj).obj (op U))
    {F : PresheafOfModules.{max v w} (ringPresheaf O.obj)} (s : Fin n → F.obj (op U)) :
    (presheafTensorObj ((relSubmodule a).toPresheafOfModules) F).obj (op U) :=
  ∑ i : Fin n, (⟨relGen a (op U) (𝟙 U) i, relGen_mem a (op U) (𝟙 U) i⟩ :
      ((relSubmodule a).toPresheafOfModules).obj (op U)) ⊗ₜ[(ringPresheaf O.obj).obj (op U)] s i

omit [J.HasSheafCompose (forget₂ CommRingCat.{max v w} RingCat.{max v w})] in
/-- Restriction takes the `𝟙 U`-generator of the relation subpresheaf to the `f`-generator. -/
lemma relSubmodule_map_relGen {U V : C} (f : V ⟶ U) {n : ℕ}
    (a : Fin n → (ringPresheaf O.obj).obj (op U)) (i : Fin n) :
    ((relSubmodule a).toPresheafOfModules).map f.op
        (⟨relGen a (op U) (𝟙 U) i, relGen_mem a (op U) (𝟙 U) i⟩ :
          ((relSubmodule a).toPresheafOfModules).obj (op U))
      = (⟨relGen a (op V) f i, relGen_mem a (op V) f i⟩ :
          ((relSubmodule a).toPresheafOfModules).obj (op V)) := by
  refine Subtype.ext ?_
  change (freeOn O U).map f.op (relGen a (op U) (𝟙 U) i) = relGen a (op V) f i
  rw [freeOn_map_relGen, Category.comp_id, Quiver.Hom.unop_op]

omit [J.HasSheafCompose (forget₂ CommRingCat.{max v w} RingCat.{max v w})] in
/-- The restriction of the relation element along `f : V ⟶ U`. -/
lemma relElt_restrict {U V : C} (f : V ⟶ U) {n : ℕ}
    (a : Fin n → (ringPresheaf O.obj).obj (op U))
    {F : PresheafOfModules.{max v w} (ringPresheaf O.obj)} (s : Fin n → F.obj (op U)) :
    (presheafTensorObj ((relSubmodule a).toPresheafOfModules) F).map f.op (relElt a s)
      = ∑ i : Fin n, (⟨relGen a (op V) f i, relGen_mem a (op V) f i⟩ :
          ((relSubmodule a).toPresheafOfModules).obj (op V))
            ⊗ₜ[(ringPresheaf O.obj).obj (op V)] F.map f.op (s i) := by
  rw [relElt]
  refine (map_sum
      (ConcreteCategory.hom ((presheafTensorObj ((relSubmodule a).toPresheafOfModules) F).map f.op))
      _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine (tensorObj_map_tmul (O := O.obj) ((relSubmodule a).toPresheafOfModules) F f.op
      ⟨relGen a (op U) (𝟙 U) i, relGen_mem a (op U) (𝟙 U) i⟩ (s i)).trans ?_
  exact congrArg
    (fun z : ((relSubmodule a).toPresheafOfModules).obj (op V) ↦
      z ⊗ₜ[(ringPresheaf O.obj).obj (op V)] F.map f.op (s i))
    (relSubmodule_map_relGen f a i)

omit [J.HasSheafCompose (forget₂ CommRingCat.{max v w} RingCat.{max v w})] in
/-- The relation element is annihilated by the inclusion of the relation subpresheaf, tensored with
`F`. -/
lemma tensorRight_map_ι_relElt {U : C} {n : ℕ}
    (a : Fin n → (ringPresheaf O.obj).obj (op U))
    {F : PresheafOfModules.{max v w} (ringPresheaf O.obj)} (s : Fin n → F.obj (op U))
    (ha : ∑ i : Fin n, a i • s i = 0) :
    ((presheafTensorRight F).map (relSubmodule a).ι).app (op U) (relElt a s) = 0 := by
  have hst : ∀ (r : (ringPresheaf O.obj).obj (op U)) (m : (freeOn O U).obj (op U))
      (y : F.obj (op U)),
      (r • m) ⊗ₜ[(ringPresheaf O.obj).obj (op U)] y
        = m ⊗ₜ[(ringPresheaf O.obj).obj (op U)] (r • y) :=
    fun _ _ _ ↦ TensorProduct.smul_tmul _ _ _
  have hts : ∀ (m : (freeOn O U).obj (op U)) (g : Fin n → F.obj (op U)),
      m ⊗ₜ[(ringPresheaf O.obj).obj (op U)] (∑ i : Fin n, g i)
        = ∑ i : Fin n, m ⊗ₜ[(ringPresheaf O.obj).obj (op U)] g i :=
    fun _ _ ↦ TensorProduct.tmul_sum _ _ _
  have htz : ∀ m : (freeOn O U).obj (op U),
      m ⊗ₜ[(ringPresheaf O.obj).obj (op U)] (0 : F.obj (op U)) = 0 :=
    fun _ ↦ TensorProduct.tmul_zero _ _
  have key : ∀ i : Fin n, ((presheafTensorRight F).map (relSubmodule a).ι).app (op U)
          ((⟨relGen a (op U) (𝟙 U) i, relGen_mem a (op U) (𝟙 U) i⟩ :
            ((relSubmodule a).toPresheafOfModules).obj (op U))
              ⊗ₜ[(ringPresheaf O.obj).obj (op U)] s i)
        = (ModuleCat.freeMk (ULift.up (𝟙 U) : (uliftYoneda.{w} U).obj (op U)) :
            (freeOn O U).obj (op U)) ⊗ₜ[(ringPresheaf O.obj).obj (op U)] (a i • s i) := by
    intro i
    refine Eq.trans (congrArg (fun z : (freeOn O U).obj (op U) ↦
      z ⊗ₜ[(ringPresheaf O.obj).obj (op U)] s i) (relGen_id a i)) ?_
    exact hst _ _ _
  rw [relElt]
  refine (map_sum
      (ConcreteCategory.hom (((presheafTensorRight F).map (relSubmodule a).ι).app (op U))) _
        _).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ key i) ?_
  refine Eq.trans (hts _ (fun i ↦ a i • s i)).symm ?_
  rw [ha]
  exact htz _

end Element

section Criterion

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{max v w} RingCat.{max v w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max v w}]
  [HasSheafify J AddCommGrpCat.{max v w}]
  {O : Sheaf J CommRingCat.{max v w}}

/-- Every relation between sections of a flat sheaf of modules factors locally through a finite free
module. -/
theorem hasLocalSingleRelationFactorizations_of_isFlat
    {F : _root_.SheafOfModules.{max v w} (commRingSheafToRingSheaf O)}
        (hF : AlgebraicGeometry.SheafOfModules.IsFlat F) :
    HasLocalSingleRelationFactorizations O F := by
  intro U n a s ha
  have hinj := isLocallyInjective_tensorRight_map_of_isFlat hF (relSubmodule a).ι
    (Presheaf.isLocallyInjective_of_injective J _ fun X ↦
      PresheafOfModules.injective_of_mono (relSubmodule a).ι X)
  have hz : ((PresheafOfModules.toPresheaf (ringPresheaf O.obj)).map
        ((tensorRightOf O F).map (relSubmodule a).ι)).app (op U) (relElt a s)
      = ((PresheafOfModules.toPresheaf (ringPresheaf O.obj)).map
        ((tensorRightOf O F).map (relSubmodule a).ι)).app (op U) 0 := by
    rw [map_zero]
    exact tensorRight_map_ι_relElt a s ha
  have hS := Presheaf.equalizerSieve_mem J
    ((PresheafOfModules.toPresheaf (ringPresheaf O.obj)).map
      ((tensorRightOf O F).map (relSubmodule a).ι)) (relElt a s) 0 hz
  refine ⟨_, hS, ?_⟩
  intro V f hf
  have hvan : (presheafTensorObj ((relSubmodule a).toPresheafOfModules) (valR F)).map f.op
    (relElt a s)
      = 0 := Eq.trans hf (map_zero _)
  have hvan2 : ∑ i : Fin n, (⟨relGen a (op V) f i, relGen_mem a (op V) f i⟩ :
        ((relSubmodule a).toPresheafOfModules).obj (op V))
          ⊗ₜ[(ringPresheaf O.obj).obj (op V)] (valR F).map f.op (s i) = 0 :=
    (relElt_restrict f a s).symm.trans hvan
  obtain ⟨l, t, B, h1, h2⟩ := exists_relFactorization a (op V) f
    (fun i ↦ (valR F).map f.op (s i)) hvan2
  exact ⟨l, t, B, h1, fun k _ ↦ h2 k⟩

end Criterion

end DCAG.SheafOfModules
