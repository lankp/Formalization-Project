/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Yoneda
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf
import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SitesAndSheaves.EmptySheaf
public import Preliminaries.ModulesOnSites.LocallyRingedSites.LocalUnitConditions
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SitesAndSheaves.Point.ConservativeFamily
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Locally ringed sites

## References

* [Stacks Project, Tag 04EU](https://stacks.math.columbia.edu/tag/04EU)
* [Stacks Project, Tag 05D7](https://stacks.math.columbia.edu/tag/05D7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w w'

namespace AlgebraicGeometry.RingedSite

/-! ### Stalks of a locally ringed site -/

/-- A section with invertible germ is invertible on a neighbourhood. -/
private theorem point_exists_unit_restriction (X : RingedSite.{v, u, u})
    (p : X.J.Point.{u}) (U : X.C) (x : p.fiber.obj U)
    (a : X.O.obj.obj (Opposite.op U))
    (ha : IsUnit (p.toPresheafFiber U x X.O.obj a)) :
    ∃ (V : X.C) (f : V ⟶ U) (y : p.fiber.obj V),
      p.fiber.map f y = x ∧ IsUnit (X.O.obj.map f.op a) := by
  obtain ⟨w, hw⟩ := ha
  obtain ⟨V, y, b, hb⟩ :=
    p.toPresheafFiber_jointly_surjective (P := X.O.obj) (↑w⁻¹)
  let e₁ : p.fiber.Elements := p.fiber.elementsMk U x
  let e₂ : p.fiber.Elements := p.fiber.elementsMk V y
  obtain ⟨e, α, β, _⟩ := IsCofilteredOrEmpty.cone_objs e₁ e₂
  rcases e with @⟨W, z⟩
  let f : W ⟶ U := α.hom
  let g : W ⟶ V := β.hom
  have hf : p.fiber.map f z = x := α.map_val
  have hg : p.fiber.map g z = y := β.map_val
  have haW : p.toPresheafFiber W z X.O.obj (X.O.obj.map f.op a) =
      p.toPresheafFiber U x X.O.obj a := hf ▸ p.toPresheafFiber_w_apply f z X.O.obj a
  have hbW : p.toPresheafFiber W z X.O.obj (X.O.obj.map g.op b) =
      p.toPresheafFiber V y X.O.obj b := hg ▸ p.toPresheafFiber_w_apply g z X.O.obj b
  have hprod : p.toPresheafFiber W z X.O.obj
      (X.O.obj.map f.op a * X.O.obj.map g.op b) =
      p.toPresheafFiber W z X.O.obj 1 := by
    rw [map_mul, haW, hbW, ← hw, hb]
    simp
  obtain ⟨W', k, z', hkz, hprod'⟩ :=
    (p.toPresheafFiber_eq_iff' W z
      (X.O.obj.map f.op a * X.O.obj.map g.op b) 1).mp hprod
  have hmul : X.O.obj.map (k ≫ f).op a * X.O.obj.map (k ≫ g).op b = 1 := by
    simpa [Functor.map_comp, map_mul, map_one] using hprod'
  have hunit : IsUnit (X.O.obj.map (k ≫ f).op a) :=
    IsUnit.of_mul_eq_one_right (X.O.obj.map (k ≫ g).op b) (by
      simpa only [mul_comm] using hmul)
  exact ⟨W', k ≫ f, z', by simp [hkz, hf], hunit⟩

/-- If the germ of `a` or `1 - a` is a unit, then so is `a` or `1 - a` on a neighbourhood. -/
private theorem point_exists_unit_or_one_sub_unit_restriction (X : RingedSite.{v, u, u})
    (p : X.J.Point.{u}) (U : X.C) (x : p.fiber.obj U)
    (a : X.O.obj.obj (Opposite.op U))
    (ha : IsUnit (p.toPresheafFiber U x X.O.obj a) ∨
      IsUnit (1 - p.toPresheafFiber U x X.O.obj a)) :
    ∃ (V : X.C) (f : V ⟶ U) (y : p.fiber.obj V),
      p.fiber.map f y = x ∧
        (IsUnit (X.O.obj.map f.op a) ∨ IsUnit (1 - X.O.obj.map f.op a)) := by
  rcases ha with ha | ha
  · obtain ⟨V, f, y, hy, hu⟩ := point_exists_unit_restriction X p U x a ha
    exact ⟨V, f, y, hy, Or.inl hu⟩
  · obtain ⟨V, f, y, hy, hu⟩ := point_exists_unit_restriction X p U x (1 - a)
      (by simpa only [map_sub, map_one] using ha)
    exact ⟨V, f, y, hy, Or.inr (by simpa only [map_sub, map_one] using hu)⟩

/-! ### The equation `1 ≠ 0` -/

attribute [local instance] hasInitialSheafOfTypes

/-- The sheaf of sets of the structure sheaf. -/
noncomputable abbrev underlyingStructureSheaf
    (X : RingedSite.{u, v, w}) : Sheaf X.J (Type w) :=
  (sheafForget (D := CommRingCat.{w}) X.J).obj X.O

/-- The section `0`. -/
def zeroSection (X : RingedSite.{u, v, w}) :
    Sheaf.terminal X.J Types.isTerminalPUnit.{w} ⟶ underlyingStructureSheaf X :=
  ⟨{ app := fun U ↦ TypeCat.ofHom (fun _ : PUnit.{w + 1} ↦ (0 : X.O.obj.obj U))
     naturality := by
       intro U V f
       ext x
       change 0 = (X.O.obj.map f).hom 0
       exact (map_zero (X.O.obj.map f).hom).symm }⟩

/-- The section `1`. -/
def oneSection (X : RingedSite.{u, v, w}) :
    Sheaf.terminal X.J Types.isTerminalPUnit.{w} ⟶ underlyingStructureSheaf X :=
  ⟨{ app := fun U ↦ TypeCat.ofHom (fun _ : PUnit.{w + 1} ↦ (1 : X.O.obj.obj U))
     naturality := by
       intro U V f
       ext x
       change 1 = (X.O.obj.map f).hom 1
       exact (map_one (X.O.obj.map f).hom).symm }⟩

/-- The morphism from the empty sheaf to the equalizer of `0` and `1`. -/
@[stacks 05D7]
noncomputable def oneIsNeverZero (X : RingedSite.{u, v, w}) :
    ⊥_ (Sheaf X.J (Type w)) ⟶ equalizer (zeroSection X) (oneSection X) :=
  initial.to _

end AlgebraicGeometry.RingedSite

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance] CategoryTheory.hasInitialSheafOfTypes

namespace AlgebraicGeometry.RingedSite

/-- Each section `f` has a covering on which `f` or `1 - f` is a unit. -/
def LocallyEitherUnit {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w}) : Prop :=
  ∀ (U : C) (f : O.obj.obj (op U)),
    DCAG.Sheaves.LocallyRingedSite.LocallyOnCovering J U
      (fun {_} g ↦ IsUnit (O.obj.map g.op f) ∨ IsUnit (O.obj.map g.op (1 - f)))

/-- The ringed site is locally ringed: `0` and `1` agree nowhere, and for each section `f` locally
`f` or `1 - f` is a unit. -/
@[stacks 04EU]
abbrev IsLocallyRinged (X : RingedSite.{u, v, w}) : Prop :=
  IsIso (oneIsNeverZero X) ∧ LocallyEitherUnit X.O

/-! ### Nonvanishing of the stalks of the structure sheaf -/

/-- A left exact functor `F` that preserves colimits inverts the morphism from the initial object to
the equalizer of `f` and `g` if and only if `F(f)` and `F(g)` agree nowhere. -/
private lemma isIso_map_initialToEqualizer_iff
    {C : Type w} [Category.{w'} C] [HasInitial C] [HasEqualizers C]
    (F : C ⥤ Type u) [PreservesFiniteLimits F] [PreservesColimitsOfSize.{u, u} F]
    {A B : C} (f g : A ⟶ B) :
    IsIso (F.map (initial.to (equalizer f g))) ↔
      ∀ x : F.obj A, F.map f x ≠ F.map g x := by
  let hinit : IsInitial (F.obj (⊥_ C)) := initialIsInitial.isInitialObj F _
  have : IsEmpty (F.obj (⊥_ C)) := (Types.initial_iff_empty _).1 ⟨hinit⟩
  let heq := isLimitOfHasEqualizerOfPreservesLimit F f g
  constructor
  · intro h x hx
    let k : PUnit.{u + 1} ⟶ F.obj A := ↾(fun _ ↦ x)
    have hk : k ≫ F.map f = k ≫ F.map g := by
      ext z
      exact hx
    let y : F.obj (equalizer f g) := (Fork.IsLimit.lift' heq k hk).1 PUnit.unit
    have : IsIso (F.map (initial.to (equalizer f g))) := h
    exact isEmptyElim (inv (F.map (initial.to (equalizer f g))) y)
  · intro h
    rw [isIso_iff_bijective]
    refine ⟨(fun x ↦ isEmptyElim x), ?_⟩
    intro y
    have hy : F.map f (F.map (equalizer.ι f g) y) =
        F.map g (F.map (equalizer.ι f g) y) := by
      rw [← F.map_comp_apply, equalizer.condition, F.map_comp_apply]
    exact (h _ hy).elim

/-- The germ of the section `c` is `c`. -/
private lemma sheafFiber_map_section (X : RingedSite.{v, u, u}) (p : X.J.Point.{u})
    (s : Sheaf.terminal X.J Types.isTerminalPUnit.{u} ⟶ underlyingStructureSheaf X)
    (c : ∀ U, X.O.obj.obj U) (hs : ∀ U, s.hom.app U PUnit.unit = c U)
    (r : (p.presheafFiber (A := CommRingCat.{u})).obj X.O.obj)
    (hc : ∀ (U : X.C) (y : p.fiber.obj U), p.toPresheafFiber U y X.O.obj (c (op U)) = r)
    (x : (p.sheafFiber (A := Type u)).obj (Sheaf.terminal X.J Types.isTerminalPUnit.{u})) :
    (p.sheafFiberCompIso (forget CommRingCat.{u})).hom.app X.O
      ((p.sheafFiber (A := Type u)).map s x) = r := by
  change (p.presheafFiberCompIso (forget CommRingCat.{u})).hom.app X.O.obj
    (p.presheafFiber.map s.hom x) = r
  change ToType (p.presheafFiber.obj
    (Sheaf.terminal X.J Types.isTerminalPUnit.{u}).obj) at x
  obtain ⟨U, y, z, rfl⟩ := p.toPresheafFiber_jointly_surjective x
  rw [p.toPresheafFiber_naturality_apply]
  change ((p.toPresheafFiber U y (X.O.obj ⋙ forget CommRingCat.{u}) ≫
    (p.presheafFiberCompIso (forget CommRingCat.{u})).hom.app X.O.obj) (s.hom.app _ z)) = r
  rw [p.toPresheafFiber_presheafFiberCompIso_hom_app]
  exact (congrArg _ (hs _)).trans (hc U y)

/-- The germ of `0` is `0`. -/
private lemma sheafFiber_map_zeroSection (X : RingedSite.{v, u, u}) (p : X.J.Point.{u})
    (x : (p.sheafFiber (A := Type u)).obj (Sheaf.terminal X.J Types.isTerminalPUnit.{u})) :
    (p.sheafFiberCompIso (forget CommRingCat.{u})).hom.app X.O
      ((p.sheafFiber (A := Type u)).map (zeroSection X) x) = 0 :=
  sheafFiber_map_section X p _ (fun _ ↦ 0) (fun _ ↦ rfl) 0 (fun _ _ ↦ map_zero _) x

/-- The germ of `1` is `1`. -/
private lemma sheafFiber_map_oneSection (X : RingedSite.{v, u, u}) (p : X.J.Point.{u})
    (x : (p.sheafFiber (A := Type u)).obj (Sheaf.terminal X.J Types.isTerminalPUnit.{u})) :
    (p.sheafFiberCompIso (forget CommRingCat.{u})).hom.app X.O
      ((p.sheafFiber (A := Type u)).map (oneSection X) x) = 1 :=
  sheafFiber_map_section X p _ (fun _ ↦ 1) (fun _ ↦ rfl) 1 (fun _ _ ↦ map_one _) x

/-- The stalk of `oneIsNeverZero X` at `p` is an isomorphism if and only if the stalk ring is not
zero. -/
private lemma isIso_sheafFiber_map_oneIsNeverZero_iff (X : RingedSite.{v, u, u})
    (p : X.J.Point.{u}) :
    IsIso ((p.sheafFiber (A := Type u)).map (oneIsNeverZero X)) ↔
      Nontrivial ((p.presheafFiber (A := CommRingCat.{u})).obj X.O.obj) := by
  have : PreservesFiniteLimits (p.sheafFiber (A := Type u)) := inferInstance
  have : PreservesColimitsOfSize.{u, u} (p.sheafFiber (A := Type u)) := inferInstance
  have : HasColimitsOfShape (Discrete PEmpty.{1}) (Sheaf X.J (Type u)) :=
    hasInitialSheafOfTypes X.J
  rw [oneIsNeverZero, isIso_map_initialToEqualizer_iff]
  constructor
  · intro h
    rw [nontrivial_iff]
    refine ⟨0, 1, ?_⟩
    intro h01
    have : IsCofiltered p.fiber.Elements := p.isCofiltered
    let j := Classical.choice (IsCofiltered.nonempty : Nonempty p.fiber.Elements)
    let x : (p.sheafFiber (A := Type u)).obj
        (Sheaf.terminal X.J Types.isTerminalPUnit.{u}) :=
      p.toPresheafFiber j.1 j.2 (Sheaf.terminal X.J Types.isTerminalPUnit.{u}).obj PUnit.unit
    apply h x
    apply ((isIso_iff_bijective
      ((p.sheafFiberCompIso (forget CommRingCat.{u})).hom.app X.O)).mp inferInstance).1
    calc
      _ = 0 := sheafFiber_map_zeroSection X p x
      _ = 1 := h01
      _ = _ := (sheafFiber_map_oneSection X p x).symm
  · intro h x hx
    have hh := congrArg ((p.sheafFiberCompIso (forget CommRingCat.{u})).hom.app X.O) hx
    rw [sheafFiber_map_zeroSection, sheafFiber_map_oneSection] at hh
    exact (zero_ne_one :
      (0 : (p.presheafFiber (A := CommRingCat.{u})).obj X.O.obj) ≠ 1) hh

/-! ### The stalk criterion for local ringedness -/

/-- The sections `f` such that `f` or `1 - f` is a unit. -/
private noncomputable def unitOrOneSubSubfunctor (X : RingedSite.{v, u, u}) :
    Subfunctor (underlyingStructureSheaf X).obj where
  obj := fun U ↦ {a : X.O.obj.obj U | IsUnit a ∨ IsUnit (1 - a)}
  map := by
    intro U V f a ha
    change X.O.obj.obj U at a
    change IsUnit a ∨ IsUnit (1 - a) at ha
    rcases ha with ha | ha
    · exact Or.inl (ha.map (X.O.obj.map f).hom)
    · right
      change IsUnit (1 - (X.O.obj.map f).hom a)
      simpa only [map_sub, map_one] using ha.map (X.O.obj.map f).hom

/-- If the stalk rings at a conservative family of points are local, then every section is locally
one of `unitOrOneSubSubfunctor X`. -/
private theorem isIso_sheafify_unitOrOneSubSubfunctor_ι (X : RingedSite.{v, u, u})
    (P : ObjectProperty (X.J.Point.{u})) (hP : P.IsConservativeFamilyOfPoints)
    (hlocal : ∀ p, P p → IsLocalRing ((p.presheafFiber (A := CommRingCat.{u})).obj X.O.obj)) :
    IsIso ((unitOrOneSubSubfunctor X).sheafify X.J).ι := by
  let G := unitOrOneSubSubfunctor X
  let H : Sheaf X.J (Type u) := ⟨(G.sheafify X.J).toFunctor,
    (isSheaf_iff_isSheaf_of_type _ _).2
      (G.sheafify_isSheaf ((isSheaf_iff_isSheaf_of_type _ _).1
        (underlyingStructureSheaf X).property))⟩
  let i : H ⟶ underlyingStructureSheaf X := ⟨(G.sheafify X.J).ι⟩
  have hi : Mono i := (sheafToPresheaf X.J (Type u)).mono_of_mono_map (by
    change Mono (G.sheafify X.J).ι
    infer_instance)
  have hiso : IsIso i := by
    refine (hP.jointlyReflectIsomorphisms_type.isIso_iff _).2 fun Φ ↦ ?_
    let p := Φ.obj
    have := hlocal p Φ.property
    refine (isIso_iff_bijective _).2 ⟨(mono_iff_injective _).1 inferInstance, fun a ↦ ?_⟩
    obtain ⟨U, x, b, rfl⟩ := p.toPresheafFiber_jointly_surjective
      (P := (underlyingStructureSheaf X).obj) a
    change X.O.obj.obj (op U) at b
    obtain ⟨V, f, y, hy, hu⟩ := point_exists_unit_or_one_sub_unit_restriction X p U x b
      (IsLocalRing.isUnit_or_isUnit_one_sub_self _)
    let b' : H.obj.obj (op V) := ⟨X.O.obj.map f.op b, G.le_sheafify X.J _ hu⟩
    refine ⟨p.toPresheafFiber V y H.obj b', ?_⟩
    change p.presheafFiber.map i.hom (p.toPresheafFiber V y H.obj b') = _
    rw [p.toPresheafFiber_naturality_apply]
    change p.toPresheafFiber V y (underlyingStructureSheaf X).obj
      ((underlyingStructureSheaf X).obj.map f.op b) = _
    rw [← hy]
    exact p.toPresheafFiber_w_apply f y (underlyingStructureSheaf X).obj b
  exact (sheafToPresheaf X.J (Type u)).map_isIso i

/-- If the stalk rings at a conservative family of points are local, then for each section `f`
locally `f` or `1 - f` is a unit. -/
@[sga "4 IV 13.9" "b)"]
theorem locallyEitherUnit_of_local_stalks (X : RingedSite.{v, u, u})
    (P : ObjectProperty (X.J.Point.{u})) (hP : P.IsConservativeFamilyOfPoints)
    (hlocal : ∀ p, P p → IsLocalRing ((p.presheafFiber (A := CommRingCat.{u})).obj X.O.obj)) :
    LocallyEitherUnit X.O := by
  have := isIso_sheafify_unitOrOneSubSubfunctor_ι X P hP hlocal
  intro U a
  have hiapp : Function.Surjective (((unitOrOneSubSubfunctor X).sheafify X.J).ι.app (op U)) :=
    ((isIso_iff_bijective _).1 inferInstance).2
  obtain ⟨⟨b, hb⟩, hab⟩ := hiapp a
  change b = a at hab
  subst b
  refine ⟨(unitOrOneSubSubfunctor X).sieveOfSection a, hb, ?_⟩
  intro V f hf
  change IsUnit (X.O.obj.map f.op a) ∨ IsUnit (1 - X.O.obj.map f.op a) at hf
  simpa only [map_sub, map_one] using hf

/-- A ringed site with local stalk rings at a conservative family of points is locally ringed. -/
@[sga "4 IV 13.9" "b)"]
theorem isLocallyRinged_of_local_stalks (X : RingedSite.{v, u, u})
    (P : ObjectProperty (X.J.Point.{u})) (hP : P.IsConservativeFamilyOfPoints)
    (hlocal : ∀ p, P p → IsLocalRing ((p.presheafFiber (A := CommRingCat.{u})).obj X.O.obj)) :
    IsLocallyRinged X := by
  refine ⟨?_, locallyEitherUnit_of_local_stalks X P hP hlocal⟩
  rw [hP.jointlyReflectIsomorphisms_type.isIso_iff]
  intro Φ
  let : IsLocalRing ((Φ.obj.presheafFiber (A := CommRingCat.{u})).obj X.O.obj) :=
    hlocal Φ.obj Φ.property
  exact (isIso_sheafFiber_map_oneIsNeverZero_iff X Φ.obj).2 inferInstance

end AlgebraicGeometry.RingedSite
