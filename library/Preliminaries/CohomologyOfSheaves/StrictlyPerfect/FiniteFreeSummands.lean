/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfect/FiniteFreeSummands.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Geometry.RingedSpace.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Direct summands of finite free modules, and strictly perfect complexes

Let `X` be a ringed space. A complex of `O_X`-modules is strictly perfect if it is bounded and each
term is a direct summand of a finite free module. The cone of a morphism of strictly perfect
complexes is strictly perfect.

## Main definitions

* `StrictlyPerfect.structureSheafOfRings`: the structure sheaf as a sheaf of rings.
* `StrictlyPerfect.OXMod`: the category of `O_X`-modules.
* `StrictlyPerfect.structureModule` and `StrictlyPerfect.finiteFree`: the modules `O_X` and
  `O_X^{⊕ n}`.
* `StrictlyPerfect.finiteFreeIsoFree`: `O_X^{⊕ n}` as a free sheaf of modules.
* `StrictlyPerfect.IsDirectSummandOfFiniteFree` and `StrictlyPerfect.IsStrictlyPerfect`.

## Main results

* `StrictlyPerfect.isDirectSummandOfFiniteFree_biprod`: direct summands of finite free modules are
  closed under binary biproducts.
* `StrictlyPerfect.isStrictlyPerfect_map`: an additive functor which takes `O_X` to `O_Y` preserves
  strict perfection.
* `StrictlyPerfect.isStrictlyPerfect_mappingCone`: the cone of a morphism of strictly perfect
  complexes is strictly perfect.

## References

* [Stacks Project, Tag 08C4](https://stacks.math.columbia.edu/tag/08C4)
* [Stacks Project, Tag 08C5](https://stacks.math.columbia.edu/tag/08C5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

/-- For an additive functor `F` and a finite family `f`, the object `F(⨁ f)` is a retract of
`⨁ F(f)`. -/
noncomputable def CategoryTheory.Functor.retractMapBiproduct.{v₁, v₂, u₁, u₂}
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [Preadditive C]
    [Preadditive D] {J : Type} [Fintype J]
    (F : C ⥤ D) [F.Additive] (f : J → C) [HasBiproduct f] [HasBiproduct (F.obj ∘ f)] :
    Retract (F.obj (⨁ f)) (⨁ F.obj ∘ f) where
  i := F.biproductComparison f
  r := F.biproductComparison' f
  retract := by
    rw [Functor.biproductComparison, Functor.biproductComparison', biproduct.lift_desc]
    simp only [← F.map_comp, ← F.map_sum, biproduct.total, F.map_id]

namespace StrictlyPerfect

/-- A functor to types reflecting isomorphisms reflects limits of shapes whose limits it preserves
whenever the sections of the diagram are small. -/
private theorem reflectsLimitsOfSize_of_preservesLimit_of_small.{t, v, u', u, w}
    {C : Type u'} [Category.{w} C] (U : C ⥤ Type u) [U.ReflectsIsomorphisms]
    (hl : ∀ {J : Type v} [Category.{t} J] (F : J ⥤ C) [Small.{u} (F ⋙ U).sections], HasLimit F)
    (h : ∀ {J : Type v} [Category.{t} J] (F : J ⥤ C) [Small.{u} (F ⋙ U).sections],
      PreservesLimit F U) :
    ReflectsLimitsOfSize.{t, v} U :=
  { reflectsLimitsOfShape := {
    reflectsLimit := fun {F} ↦ {
      reflects := fun {c} hc ↦ by
        let : HasLimit (F ⋙ U) := ⟨⟨_, hc⟩⟩
        let : Small.{u} (F ⋙ U).sections :=
          (Types.hasLimit_iff_small_sections _).mp inferInstance
        let := h F
        let := hl F
        let : ReflectsLimit F U := reflectsLimit_of_reflectsIsomorphisms F U
        exact ⟨isLimitOfReflects U hc⟩ } } }

/-- The forgetful functor from rings to types reflects limits, also of diagrams larger than the
rings. -/
theorem ringForget_reflectsLimits.{u, v, t} :
    ReflectsLimitsOfSize.{t, v} (forget RingCat.{u}) :=
  reflectsLimitsOfSize_of_preservesLimit_of_small _ (fun _ _ ↦ inferInstance) fun F ↦
    preservesLimit_of_preserves_limit_cone (RingCat.limitConeIsLimit F)
      (Types.Small.limitConeIsLimit _)

/-- The structure sheaf of `X` as a sheaf of rings. -/
noncomputable def structureSheafOfRings.{u, v} (X : RingedSpace.{u, v}) :
    Sheaf (Opens.grothendieckTopology X.carrier) RingCat.{u} := by
  letI : PreservesLimitsOfSize.{v, v} (forget CommRingCat.{u}) :=
    Functor.instPreservesLimitsOfSizeOfIsRightAdjoint _
  letI : ReflectsLimitsOfSize.{v, v} (forget RingCat.{u}) :=
    ringForget_reflectsLimits
  refine ⟨X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}, ?_⟩
  apply Presheaf.isSheaf_of_isSheaf_comp (Opens.grothendieckTopology X.carrier)
    (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) (forget RingCat.{u})
  exact Presheaf.isSheaf_comp_of_isSheaf _ X.presheaf (forget CommRingCat.{u})
    X.sheaf.property

/-- The category of `O_X`-modules with sections in the universe `w`. It is an abbreviation, so that
the instances for sheaves of modules apply. -/
abbrev OXMod.{u, w, v} (X : RingedSpace.{u, v}) : Type _ :=
  SheafOfModules.{w} (structureSheafOfRings X)

/-- The functor raising the universe of the sections of an `O_X`-module. -/
noncomputable def moduleULift.{w', w, u, v} (X : RingedSpace.{u, v}) :
    OXMod.{u, w} X ⥤ OXMod.{u, max w w'} X where
  obj M := by
    letI : ∀ U, Module ((structureSheafOfRings X).obj.obj U)
        ((M.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{w'}).obj U) :=
      fun U ↦ inferInstanceAs (Module _ (ULift.{w'} (M.val.obj U)))
    exact
      { val := PresheafOfModules.ofPresheaf
          (M.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{w'})
          (fun _ _ f r x ↦ congrArg ULift.up (M.val.map_smul f r x.down))
        isSheaf := Presheaf.isSheaf_comp_of_isSheaf _ _ AddCommGrpCat.uliftFunctor M.isSheaf }
  map f :=
    { val :=
        { app := fun U ↦ (ModuleCat.uliftFunctor _).map (f.val.app U)
          naturality := fun g ↦ by
            ext x
            exact congrArg ULift.up (congrArg (fun f ↦ f x.down) (f.val.naturality g)) } }

universe u v w w'

/-- Raising the universe of the sections preserves addition of morphisms. -/
instance (X : RingedSpace.{u, v}) :
    (moduleULift.{w', w} X).Additive where
  map_add := by intros; ext U x; rfl

/-- Raising the universe of the sections is fully faithful. -/
noncomputable def moduleULiftFullyFaithful (X : RingedSpace.{u, v}) :
    (moduleULift.{w', w} X).FullyFaithful where
  preimage f :=
    { val :=
        { app := fun U ↦ (ModuleCat.fullyFaithfulUliftFunctor _).preimage (f.val.app U)
          naturality := fun g ↦ by
            ext x
            exact congrArg ULift.down
              (congrArg (fun f ↦ f (ULift.up x)) (f.val.naturality g)) } }

/-- The forgetful functor from abelian groups to types reflects limits, also of diagrams larger
than the groups. -/
theorem groupForget_reflectsLimitsOfSize :
    ReflectsLimitsOfSize.{v, w'} (forget AddCommGrpCat.{u}) :=
  reflectsLimitsOfSize_of_preservesLimit_of_small _ (fun _ _ ↦ inferInstance) fun F ↦
    preservesLimit_of_preserves_limit_cone (AddCommGrpCat.limitConeIsLimit F)
      (Types.Small.limitConeIsLimit _)

variable (X : RingedSpace.{u, v})

/-- The category of `O_X`-modules has finite biproducts. -/
noncomputable instance : HasFiniteBiproducts (OXMod.{u, w} X) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The category of `O_X`-modules has binary biproducts. -/
noncomputable instance : HasBinaryBiproducts (OXMod.{u, w} X) :=
  hasBinaryBiproducts_of_finite_biproducts _

/-- The structure sheaf `O_X` as a module over itself. -/
noncomputable def structureModule (X : RingedSpace.{u, v}) :
    OXMod.{u, u} X := by
  letI : PreservesLimitsOfSize.{v, v} (forget CommRingCat.{u}) :=
    Functor.instPreservesLimitsOfSizeOfIsRightAdjoint _
  letI : ReflectsLimitsOfSize.{v, v} (forget AddCommGrpCat.{u}) :=
    groupForget_reflectsLimitsOfSize
  refine ⟨PresheafOfModules.unit (structureSheafOfRings X).obj, ?_⟩
  apply Presheaf.isSheaf_of_isSheaf_comp (Opens.grothendieckTopology X.carrier)
    (PresheafOfModules.unit (structureSheafOfRings X).obj).presheaf (forget AddCommGrpCat.{u})
  exact Presheaf.isSheaf_comp_of_isSheaf _ X.presheaf (forget CommRingCat.{u})
    X.sheaf.property

/-- The finite free module `O_X^{⊕ n}`. -/
@[sga "6 II 2.0" "partial", sga "6 X 6.1" "special case"]
noncomputable def finiteFree (X : RingedSpace.{u, v}) (n : ℕ) :
    OXMod.{u, u} X :=
  biproduct (fun _ : Fin n ↦ structureModule X)

variable {X}

/-- An `O_X`-module is a direct summand of a finite free module if it is a retract of `O_X^{⊕ n}`
for some `n`, both taken in their common universe. -/
@[sga "6 I 4.8" "partial", sga "6 I 7.1.1"]
def IsDirectSummandOfFiniteFree {X : RingedSpace.{u, v}}
    (E : OXMod.{u, w} X) : Prop :=
  ∃ n : ℕ, Nonempty (Retract ((moduleULift.{u, w} X).obj E)
    ((moduleULift.{w, u} X).obj (finiteFree X n)))

/-- A module whose sections are in the universe of the rings is a direct summand of a finite free
module exactly if it is a retract of some `O_X^{⊕ n}`. -/
theorem isDirectSummandOfFiniteFree_iff_retract
    {X : RingedSpace.{u, v}} (E : OXMod.{u, u} X) :
    IsDirectSummandOfFiniteFree E ↔ ∃ n : ℕ, Nonempty (Retract E (finiteFree X n)) := by
  constructor
  · rintro ⟨n, ⟨r⟩⟩
    let hF : (moduleULift.{u, u} X).FullyFaithful := moduleULiftFullyFaithful X
    refine ⟨n, ⟨⟨hF.preimage r.i, hF.preimage r.r, ?_⟩⟩⟩
    apply hF.map_injective
    simp [r.retract]
  · rintro ⟨n, ⟨r⟩⟩
    exact ⟨n, ⟨r.map (moduleULift.{u, u} X)⟩⟩

/-- A retract of a direct summand of a finite free module is one. -/
theorem isDirectSummandOfFiniteFree_of_retract {E F : OXMod.{u, w} X} (ρ : Retract E F)
    (hF : IsDirectSummandOfFiniteFree F) : IsDirectSummandOfFiniteFree E := by
  obtain ⟨n, ⟨σ⟩⟩ := hF
  exact ⟨n, ⟨(ρ.map (moduleULift X)).trans σ⟩⟩

/-- A module isomorphic to a direct summand of a finite free module is one. -/
theorem isDirectSummandOfFiniteFree_of_iso {E E' : OXMod.{u, w} X} (e : E ≅ E')
    (h : IsDirectSummandOfFiniteFree E') : IsDirectSummandOfFiniteFree E :=
  isDirectSummandOfFiniteFree_of_retract e.retract h

/-- A zero module is a direct summand of a finite free module. -/
theorem isDirectSummandOfFiniteFree_of_isZero {E : OXMod.{u, w} X} (hE : IsZero E) :
    IsDirectSummandOfFiniteFree E := by
  refine ⟨0, ⟨⟨0, 0, ?_⟩⟩⟩
  rw [zero_comp, ← CategoryTheory.Functor.map_id, hE.eq_of_src (𝟙 E) 0,
    CategoryTheory.Functor.map_zero]

/-- The object `A^{⊕ a} ⊞ A^{⊕ b}` is a retract of `A^{⊕ (a + b)}`. -/
private noncomputable def biprodBiproductRetract {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] (A : C) (a b : ℕ) :
    Retract ((⨁ fun _ : Fin a ↦ A) ⊞ (⨁ fun _ : Fin b ↦ A)) (⨁ fun _ : Fin (a + b) ↦ A) where
  i := biprod.desc (biproduct.desc fun i ↦ biproduct.ι (fun _ ↦ A) (Fin.castAdd b i))
    (biproduct.desc fun j ↦ biproduct.ι (fun _ ↦ A) (Fin.natAdd a j))
  r := biprod.lift (biproduct.lift fun i ↦ biproduct.π (fun _ ↦ A) (Fin.castAdd b i))
    (biproduct.lift fun j ↦ biproduct.π (fun _ ↦ A) (Fin.natAdd a j))
  retract := by
    ext <;> simp [biproduct.ι_π, Fin.ext_iff] <;> lia

/-- The biproduct of two direct summands of finite free modules is one. -/
theorem isDirectSummandOfFiniteFree_biprod {A B : OXMod.{u, w} X}
    (hA : IsDirectSummandOfFiniteFree A) (hB : IsDirectSummandOfFiniteFree B) :
    IsDirectSummandOfFiniteFree (A ⊞ B) := by
  obtain ⟨a, ⟨ρA⟩⟩ := hA
  obtain ⟨b, ⟨ρB⟩⟩ := hB
  let L := moduleULift.{u, w} X
  let R := moduleULift.{w, u} X
  let : PreservesBinaryBiproducts L := preservesBinaryBiproducts_of_preservesBiproducts L
  let : PreservesBinaryBiproducts R := preservesBinaryBiproducts_of_preservesBiproducts R
  refine ⟨a + b, ⟨(L.mapBiprod A B).retract.trans (Retract.trans ?_
    ((R.mapBiprod (finiteFree X a) (finiteFree X b)).symm.retract.trans
      ((biprodBiproductRetract (structureModule X) a b).map R)))⟩⟩
  refine ⟨biprod.map ρA.i ρB.i, biprod.map ρA.r ρB.r, ?_⟩
  apply biprod.hom_ext <;> simp

/-- A complex of `O_X`-modules is strictly perfect if it is bounded and each term is a direct
summand of a finite free module. -/
@[sga "6 I 2.1" "special case", sga "6 I 7.1.1" "special case", stacks 08C4]
structure IsStrictlyPerfect {X : RingedSpace.{u, v}}
    (E : CochainComplex (OXMod.{u, w} X) ℤ) : Prop where
  /-- Only finitely many terms are nonzero. -/
  bounded : {i : ℤ | ¬ IsZero (E.X i)}.Finite
  /-- Each term is a direct summand of a finite free module. -/
  directSummand : ∀ i : ℤ, IsDirectSummandOfFiniteFree (E.X i)

section Map

variable {Y : RingedSpace.{u, v}} (F : OXMod.{u, u, v} X ⥤ OXMod.{u, u, v} Y) [F.Additive]

/-- An additive functor which takes `O_X` to `O_Y` preserves direct summands of finite free
modules. -/
theorem isDirectSummandOfFiniteFree_map (e : F.obj (structureModule X) ≅ structureModule Y)
    {E : OXMod.{u, u, v} X} (hE : IsDirectSummandOfFiniteFree E) :
    IsDirectSummandOfFiniteFree (F.obj E) := by
  obtain ⟨n, ⟨ρ⟩⟩ := (isDirectSummandOfFiniteFree_iff_retract E).mp hE
  exact (isDirectSummandOfFiniteFree_iff_retract _).mpr
    ⟨n, ⟨(ρ.map F).trans ((F.retractMapBiproduct fun _ : Fin n ↦ structureModule X).trans
      (Retract.ofIso (biproduct.mapIso fun _ : Fin n ↦ e)))⟩⟩

/-- An additive functor which takes `O_X` to `O_Y` preserves strictly perfect complexes. -/
theorem isStrictlyPerfect_map (e : F.obj (structureModule X) ≅ structureModule Y)
    {P : CochainComplex (OXMod.{u, u, v} X) ℤ} (hP : IsStrictlyPerfect P) :
    IsStrictlyPerfect ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) where
  bounded := hP.bounded.subset fun _ hi hz ↦ hi (F.map_isZero hz)
  directSummand i := isDirectSummandOfFiniteFree_map F e (hP.directSummand i)

end Map

/-- The finite free module `O_X^{⊕ n}` is the free sheaf of modules on `n` generators. -/
noncomputable def finiteFreeIsoFree (X : RingedSpace.{w, w}) (n : ℕ) :
    finiteFree X n ≅
      SheafOfModules.free (R := structureSheafOfRings X) (ULift.{w} (Fin n)) :=
  (biproduct.whiskerEquiv
    (g := fun _ : ULift.{w} (Fin n) ↦ SheafOfModules.unit (structureSheafOfRings X))
    Equiv.ulift.symm (fun _ ↦ Iso.refl _)).trans (biproduct.isoCoproduct _)

/-- The free sheaf of modules on a finite set is a direct summand of a finite free module. -/
theorem isDirectSummandOfFiniteFree_free (X : RingedSpace.{w, w}) (I : Type w) [Finite I] :
    IsDirectSummandOfFiniteFree (SheafOfModules.free (R := structureSheafOfRings X) I) :=
  (isDirectSummandOfFiniteFree_iff_retract _).2 ⟨_, ⟨((SheafOfModules.freeFunctor.mapIso
    ((Finite.equivFin I).trans Equiv.ulift.symm).toIso) ≪≫ (finiteFreeIsoFree X _).symm).retract⟩⟩

/-- A strictly perfect complex vanishes in all large degrees. -/
theorem IsStrictlyPerfect.exists_forall_gt_isZero {E : CochainComplex (OXMod.{u, w} X) ℤ}
    (hE : IsStrictlyPerfect E) : ∃ b : ℤ, ∀ i : ℤ, b < i → IsZero (E.X i) := by
  obtain ⟨b, hb⟩ := hE.bounded.bddAbove
  exact ⟨b, fun i hi ↦ not_not.mp fun h ↦ absurd (hb h) (not_le.mpr hi)⟩

/-- A strictly perfect complex vanishes in all small degrees. -/
theorem IsStrictlyPerfect.exists_forall_lt_isZero {E : CochainComplex (OXMod.{u, w} X) ℤ}
    (hE : IsStrictlyPerfect E) : ∃ a : ℤ, ∀ i : ℤ, i < a → IsZero (E.X i) := by
  obtain ⟨a, ha⟩ := hE.bounded.bddBelow
  exact ⟨a, fun i hi ↦ not_not.mp fun h ↦ absurd (ha h) (not_le.mpr hi)⟩

/-- The cone of a morphism of strictly perfect complexes is strictly perfect. -/
@[stacks 08C5]
theorem isStrictlyPerfect_mappingCone {K L : CochainComplex (OXMod.{u, w} X) ℤ}
    (f : K ⟶ L) [HomologicalComplex.HasHomotopyCofiber f]
    (hK : IsStrictlyPerfect K) (hL : IsStrictlyPerfect L) :
    IsStrictlyPerfect (CochainComplex.mappingCone f) := by
  constructor
  · have hsub : {i : ℤ | ¬ IsZero ((CochainComplex.mappingCone f).X i)} ⊆
        (fun i ↦ i - 1) '' {i : ℤ | ¬ IsZero (K.X i)} ∪ {i : ℤ | ¬ IsZero (L.X i)} := by
      intro i hi
      rw [Set.mem_ofPred_eq, CochainComplex.mappingCone.isZero_X_iff, not_and_or] at hi
      rcases hi with hK' | hL'
      · exact Or.inl ⟨i + 1, hK', by ring⟩
      · exact Or.inr hL'
    exact Set.Finite.subset ((hK.bounded.image _).union hL.bounded) hsub
  · intro i
    refine isDirectSummandOfFiniteFree_of_iso
      (HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) (by simp)) ?_
    exact isDirectSummandOfFiniteFree_biprod (hK.directSummand (i + 1)) (hL.directSummand i)

end StrictlyPerfect
