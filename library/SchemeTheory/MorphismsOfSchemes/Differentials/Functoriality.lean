/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/Functoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.SquareZeroExtension
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import Preliminaries.SheavesOfModules.Differentials.Functoriality
public import Preliminaries.Tags.StacksAttribute

/-!
# Functoriality of relative differentials

A commutative square of schemes with edges `f : X' ⟶ X`, `p : X ⟶ S`, `p' : X' ⟶ S'` and `g : S' ⟶
S` gives a unique map `f^* Ω_{X/S} ⟶ Ω_{X'/S'}` that takes `d h` to `d (f^♯ h)`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsRelativeDifferentialsMap`: the condition on the map.
* `AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap`: the map.

## Main results

* `AlgebraicGeometry.Scheme.Hom.existsUnique_relativeDifferentialsMap`: existence and uniqueness.
* `AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_app_d`: the value on `d h`.

## References

* [Stacks Project, Tag 01UV](https://stacks.math.columbia.edu/tag/01UV)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism `c : f^* Ω_{X/S} ⟶ Ω_{X'/S'}` is the map of relative differentials if its adjoint
`Ω_{X/S} ⟶ f_* Ω_{X'/S'}` takes `d h` to `d (f^♯ h)`. -/
def IsRelativeDifferentialsMap {X' X S' S : Scheme.{u}} (f : X' ⟶ X)
    (p : X ⟶ S) (p' : X' ⟶ S')
    (c : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials p') : Prop :=
  ∀ (U : X.Opens) (h : Γ(X, U)),
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
        (relativeDifferentials p) (relativeDifferentials p') c).val.app (.op U)).hom
          ((universalRelativeDerivation p).d h) =
      (universalRelativeDerivation p').d ((f.app U).hom h)

/-- A map of relative differentials of schemes is one of the underlying ringed spaces. -/
private lemma isRelativeDifferentialsMap_iff_ringedSpace {X' X S' S : Scheme.{u}}
    (f : X' ⟶ X) (p : X ⟶ S) (p' : X' ⟶ S')
    (c : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials p') :
    IsRelativeDifferentialsMap f p p' c ↔
      SheafOfModules.IsDifferentialMap f.toLRSHom.toShHom p.toLRSHom.toShHom
        p'.toLRSHom.toShHom c :=
  Iff.rfl

/-- A commutative square of schemes is a commutative square of ringed spaces. -/
lemma toShHom_comm {X' X S' S : Scheme.{u}} {f : X' ⟶ X} {p : X ⟶ S} {p' : X' ⟶ S'}
    {g : S' ⟶ S} (hcomm : f ≫ p = p' ≫ g) :
    f.toLRSHom.toShHom ≫ p.toLRSHom.toShHom =
      p'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom := by
  have hL : f.toLRSHom ≫ p.toLRSHom = p'.toLRSHom ≫ g.toLRSHom := by
    simpa only [Scheme.Hom.comp_toLRSHom] using congrArg Scheme.Hom.toLRSHom hcomm
  simpa only [LocallyRingedSpace.comp_toShHom] using
    congrArg LocallyRingedSpace.Hom.toShHom hL

/-- For a commutative square of schemes there is a unique morphism `f^* Ω_{X/S} ⟶ Ω_{X'/S'}` that
takes `d h` to `d (f^♯ h)` ([Stacks, Tag 01UV]). -/
@[stacks 01UV,
  ega "IV 16.5.13" "more general",
  ega "IV 17.3.6" "more general",
  sga "3 III 0.1.7" "partial"]
theorem existsUnique_relativeDifferentialsMap {X' X S' S : Scheme.{u}} (f : X' ⟶ X)
    (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ p = p' ≫ g) :
    ∃! c : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials p', IsRelativeDifferentialsMap f p p' c := by
  obtain ⟨c, hc, hu⟩ := SheafOfModules.existsUnique_differentialMap
    f.toLRSHom.toShHom p.toLRSHom.toShHom p'.toLRSHom.toShHom g.toLRSHom.toShHom
    (toShHom_comm hcomm)
  exact ⟨c, (isRelativeDifferentialsMap_iff_ringedSpace f p p' c).mpr hc,
    fun d hd ↦ hu d ((isRelativeDifferentialsMap_iff_ringedSpace f p p' d).mp hd)⟩

/-- The morphism `f^* Ω_{X/S} ⟶ Ω_{X'/S'}` of a commutative square of schemes. -/
@[stacks 04FC "the second arrow",
  stacks 01UZ "the functorial second arrow"]
noncomputable def relativeDifferentialsMap {X' X S' S : Scheme.{u}} (f : X' ⟶ X)
    (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ p = p' ≫ g) :
    (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶ relativeDifferentials p' :=
  Classical.choose (existsUnique_relativeDifferentialsMap f p p' g hcomm)

/-- The morphism `relativeDifferentialsMap` is the map of relative differentials. -/
theorem isRelativeDifferentialsMap_relativeDifferentialsMap {X' X S' S : Scheme.{u}}
    (f : X' ⟶ X) (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ p = p' ≫ g) :
    IsRelativeDifferentialsMap f p p' (relativeDifferentialsMap f p p' g hcomm) :=
  (Classical.choose_spec (existsUnique_relativeDifferentialsMap f p p' g hcomm)).1

/-- The adjoint of `relativeDifferentialsMap f p p' g hcomm` takes `d x` to `d (f^♯ x)`. -/
theorem relativeDifferentialsMap_app_d {X' X S' S : Scheme.{u}} {f : X' ⟶ X} {p : X ⟶ S}
    {p' : X' ⟶ S'} (g : S' ⟶ S) (hcomm : f ≫ p = p' ≫ g) (U : X.Opens) (x : Γ(X, U)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (relativeDifferentials p)
        (relativeDifferentials p') (relativeDifferentialsMap f p p' g hcomm)).val.app
          (.op U)).hom ((universalRelativeDerivation p).d x) =
      (universalRelativeDerivation p').d ((f.app U).hom x) :=
  isRelativeDifferentialsMap_relativeDifferentialsMap f p p' g hcomm U x

/-- A morphism `f^* Ω_{X/S} ⟶ Ω_{X'/S'}` is the map of relative differentials if and only if it is
`relativeDifferentialsMap`. -/
@[stacks 01UV "characterization of the canonical map"]
theorem isRelativeDifferentialsMap_iff_eq {X' X S' S : Scheme.{u}} (f : X' ⟶ X)
    (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ p = p' ≫ g)
    (c : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials p') :
    IsRelativeDifferentialsMap f p p' c ↔ c = relativeDifferentialsMap f p p' g hcomm := by
  refine ⟨fun hc ↦ (Classical.choose_spec
    (existsUnique_relativeDifferentialsMap f p p' g hcomm)).2 c hc, fun hc ↦ ?_⟩
  rw [hc]
  exact isRelativeDifferentialsMap_relativeDifferentialsMap f p p' g hcomm

section Unique

variable {X' X S' S : Scheme.{u}} {f : X' ⟶ X} {p : X ⟶ S} {p' : X' ⟶ S'}

/-- A morphism of relative differentials compatible with the universal derivations is the
canonical map of any commutative square with the same three edges. -/
theorem IsRelativeDifferentialsMap.eq_relativeDifferentialsMap
    {c : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶ relativeDifferentials p'}
    (hc : IsRelativeDifferentialsMap f p p' c) (g : S' ⟶ S) (hcomm : f ≫ p = p' ≫ g) :
    c = relativeDifferentialsMap f p p' g hcomm :=
  (isRelativeDifferentialsMap_iff_eq f p p' g hcomm c).mp hc

/-- Two morphisms of relative differentials compatible with the universal derivations are equal.
-/
theorem IsRelativeDifferentialsMap.unique (g : S' ⟶ S) (hcomm : f ≫ p = p' ≫ g)
    {c d : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶ relativeDifferentials p'}
    (hc : IsRelativeDifferentialsMap f p p' c) (hd : IsRelativeDifferentialsMap f p p' d) :
    c = d :=
  (hc.eq_relativeDifferentialsMap g hcomm).trans (hd.eq_relativeDifferentialsMap g hcomm).symm

end Unique

/-- The canonical morphism `Ω_{X/S} ⟶ Ω_{X/Y}` of a composable pair `X ⟶ Y ⟶ S`, obtained
from the canonical morphism of the square whose horizontal edges are the identity of `X` and
`g`. -/
noncomputable def toRelativeDifferentials {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) :
    relativeDifferentials (f ≫ g) ⟶ relativeDifferentials f :=
  ((Scheme.Modules.pullbackId X).inv.app (relativeDifferentials (f ≫ g))) ≫
    relativeDifferentialsMap (𝟙 X) (f ≫ g) f g (by simp)

/-- The transpose of a morphism out of the pullback along an identity is its action on sections,
read through the component of the isomorphism identifying that pullback with the identity
functor. -/
theorem pullbackId_adjoint_apply {X : Scheme.{u}} (M N : X.Modules)
    (b : (Scheme.Modules.pullback (𝟙 X)).obj M ⟶ N) (U : X.Opens)
    (s : M.presheaf.obj (.op U)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv M N b).val.app
      (.op U)).hom s =
      (b.app U).hom ((((Scheme.Modules.pullbackId X).inv.app M).app U).hom s) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)
  let i := (Scheme.Modules.pullbackId X).inv.app M
  have hu := unit_conjugateEquiv Adjunction.id adj (Scheme.Modules.pullbackId X).hom M
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at hu
  have hpid : (Scheme.Modules.pushforwardId X).inv.app M =
      adj.unit.app M ≫ (Scheme.Modules.pushforward (𝟙 X)).map
        ((Scheme.Modules.pullbackId X).hom.app M) := by simpa using hu
  have hunit : adj.unit.app M = (Scheme.Modules.pushforwardId X).inv.app M ≫
      (Scheme.Modules.pushforward (𝟙 X)).map i := by
    have hc := congrArg (fun t => t ≫ (Scheme.Modules.pushforward (𝟙 X)).map i) hpid
    simpa [Functor.map_comp, Category.assoc] using hc.symm
  rw [Adjunction.homEquiv_apply, hunit]
  change (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward (𝟙 X)).map b) U)
      ((Scheme.Modules.Hom.app ((Scheme.Modules.pushforward (𝟙 X)).map i) U)
        ((Scheme.Modules.Hom.app ((Scheme.Modules.pushforwardId X).inv.app M) U) s)) = _
  rw [Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardId_inv_app_app]
  rfl

/-- **The canonical morphisms of two squares stacked horizontally compose to the canonical
morphism of the outer square**, in the form of the defining compatibility: if `a` is compatible
with the universal derivations for the square with structure morphisms `p` and `q`, and `b` is
compatible for the square with structure morphisms `q` and `p'` whose source morphism is the
identity, then their composite is compatible for the square with structure morphisms `p` and
`p'`. The composite is read through the component of the isomorphism identifying the pullback
along an identity with the identity functor. -/
theorem isRelativeDifferentialsMap_comp {X' X S' S : Scheme.{u}} (f : X' ⟶ X) (p : X ⟶ S)
    (q : X' ⟶ S) (p' : X' ⟶ S')
    (a : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶ relativeDifferentials q)
    (b : (Scheme.Modules.pullback (𝟙 X')).obj (relativeDifferentials q) ⟶
      relativeDifferentials p')
    (ha : IsRelativeDifferentialsMap f p q a)
    (hb : IsRelativeDifferentialsMap (𝟙 X') q p' b) :
    IsRelativeDifferentialsMap f p p'
      (a ≫ ((Scheme.Modules.pullbackId X').inv.app (relativeDifferentials q) ≫ b)) := by
  intro U s
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let Ωq : X'.Modules := relativeDifferentials q
  let Ωp' : X'.Modules := relativeDifferentials p'
  let i := (Scheme.Modules.pullbackId X').inv.app Ωq
  have hn := adj.homEquiv_naturality_right a (i ≫ b)
  have hnval := congrArg (fun e => (e.val.app (.op U)).hom
    ((universalRelativeDerivation p).d s)) hn
  rw [hnval]
  change (((Scheme.Modules.pushforward f).map (i ≫ b)).app U).hom
      (((adj.homEquiv (relativeDifferentials p) Ωq a).val.app (.op U)).hom
        ((universalRelativeDerivation p).d s)) = _
  rw [ha U s]
  have hmap : (((Scheme.Modules.pushforward f).map (i ≫ b)).app U).hom
      ((universalRelativeDerivation q).d ((f.app U).hom s)) =
      (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X')).homEquiv Ωq Ωp' b).val.app
        (.op (f ⁻¹ᵁ U))).hom ((universalRelativeDerivation q).d ((f.app U).hom s)) := by
    change ((i ≫ b).app (f ⁻¹ᵁ U)).hom
        ((universalRelativeDerivation q).d ((f.app U).hom s)) = _
    change (b.app (f ⁻¹ᵁ U)).hom ((i.app (f ⁻¹ᵁ U)).hom
        ((universalRelativeDerivation q).d ((f.app U).hom s))) = _
    exact (pullbackId_adjoint_apply Ωq Ωp' b (f ⁻¹ᵁ U) _).symm
  rw [hmap]
  exact hb (f ⁻¹ᵁ U) ((f.app U).hom s)

/-- **The canonical morphisms of two squares stacked horizontally compose to the canonical
morphism of the outer square.** The intermediate structure morphism `q` is only required to
satisfy `f ≫ p = q`. -/
theorem relativeDifferentialsMap_comp {X' X S' S : Scheme.{u}} (f : X' ⟶ X) (p : X ⟶ S)
    (q : X' ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S) (hq : f ≫ p = q) (hcomm : q = p' ≫ g) :
    relativeDifferentialsMap f p q (𝟙 S) (hq.trans (Category.comp_id q).symm) ≫
        ((Scheme.Modules.pullbackId X').inv.app (relativeDifferentials q) ≫
          relativeDifferentialsMap (𝟙 X') q p' g ((Category.id_comp q).trans hcomm)) =
      relativeDifferentialsMap f p p' g (hq.trans hcomm) :=
  (isRelativeDifferentialsMap_iff_eq f p p' g (hq.trans hcomm) _).mp
    (isRelativeDifferentialsMap_comp f p q p' _ _
      (isRelativeDifferentialsMap_relativeDifferentialsMap f p q (𝟙 S) _)
      (isRelativeDifferentialsMap_relativeDifferentialsMap (𝟙 X') q p' g _))

end AlgebraicGeometry.Scheme.Hom
