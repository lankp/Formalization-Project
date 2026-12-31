/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/UniversalOver.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalBaseChange
public import SchemeTheory.Divisors.ProjectiveBundle.Universal

/-!
# Morphisms to a projective bundle over its base

Let `X` be a scheme, `F` a quasi-coherent `𝒪_X`-module and `π : 𝐏(F) ⟶ X` its projective bundle. The
morphisms `T ⟶ 𝐏(F)` over `f : T ⟶ X` are the invertible quotients of `f^*F`, up to isomorphism
([Stacks, Tag 01O4]).

The projective bundle of `f^*F` is the base change of `𝐏(F)` along `f`
(`DCAG.RelativeProj.isPullback_projectiveBundleBaseChange`). So the morphisms `T ⟶ 𝐏(F)` over `f`
are the sections of `𝐏(F') ⟶ T`, for `F' ≅ f^*F`, and these correspond to the invertible quotients
of `F'` (`DCAG.RelativeProj.TautologicalDatum.sectionsEquivInvertibleQuotients`) if the pullback of
the tautological quotient `π^*F ⟶ 𝒪(1)` to `𝐏(F')` is universal. This condition, for all `T`, is
`DCAG.RelativeProj.TautologicalDatum.IsUniversalOver`. The tautological datum
`DCAG.RelativeProj.tautologicalDatum` satisfies it, by
`DCAG.RelativeProj.isUniversalOver_tautologicalDatum`.

## Main definitions

* `DCAG.RelativeProj.overMorphismEquivSection`: the morphisms `T ⟶ 𝐏(F)` over `f` are the sections
  of `𝐏(F') ⟶ T`, for any `F' ≅ f^*F`.
* `DCAG.RelativeProj.TautologicalDatum.overQuotientMap` and
  `DCAG.RelativeProj.TautologicalDatum.overQuotient`: the invertible quotient `F' ≅ f^*F ⟶ h^*𝒪(1)`
  that a morphism `h : T ⟶ 𝐏(F)` over `f` gives.
* `DCAG.RelativeProj.TautologicalDatum.IsUniversalOver`: every base change of the tautological datum
  is universal.
* `DCAG.RelativeProj.TautologicalDatum.overMorphismEquivInvertibleQuotients`: the morphisms
  `T ⟶ 𝐏(F)` over `f` are the invertible quotients of `f^*F` up to isomorphism.
* `DCAG.RelativeProj.TautologicalDatum.classifyingMorphismOver`: the morphism `T ⟶ 𝐏(F)` over `f`
  that an invertible quotient of `f^*F` defines.

## Main results

* `DCAG.RelativeProj.TautologicalDatum.epi_overQuotientMap`: the quotient map given by a morphism
  over the base is surjective.
* `DCAG.RelativeProj.TautologicalDatum.isUniversalOver_of_isEmpty`: over a scheme with no points
  every tautological datum is universal over the base.

## Implementation notes

The module `F'` with an isomorphism `F' ≅ f^*F` stands in place of `f^*F`, since the restriction of
a module to a subscheme is often given as a module of its own.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 01O2](https://stacks.math.columbia.edu/tag/01O2)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

open DCAG.Divisors

variable {X : Scheme.{u}} {F : X.Modules} [F.IsQuasicoherent] {T : Scheme.{u}} {f : T ⟶ X}
  (F' : T.Modules) [F'.IsQuasicoherent] (hF : F' ≅ (Scheme.Modules.pullback f).obj F)

/-! ### Morphisms over the base are sections of the base change -/

/-- **The morphisms `T ⟶ 𝐏(F)` whose composite with `π` is `f` are the sections of
`π' : 𝐏(F') ⟶ T`**, for any quasi-coherent `F'` on `T` identified with `f^*F`.

Both directions are the universal property of the fibre product, the square of
`DCAG.RelativeProj.isPullback_projectiveBundleBaseChange` being cartesian: a morphism over `f`
is paired with the identity of `T` to give a section, and a section is composed with the
base-change comparison `b : 𝐏(F') ⟶ 𝐏(F)` to give a morphism over `f`. No tautological datum and
no hypothesis enter. -/
def overMorphismEquivSection :
    { h : T ⟶ projectiveBundle X F // h ≫ projectiveBundleToBase X F = f } ≃
      { σ : T ⟶ projectiveBundle T F' // σ ≫ projectiveBundleToBase T F' = 𝟙 T } where
  toFun h :=
    ⟨(isPullback_projectiveBundleBaseChange f F F' hF).lift h.1 (𝟙 T)
        (by rw [h.2, Category.id_comp]),
      (isPullback_projectiveBundleBaseChange f F F' hF).lift_snd _ _ _⟩
  invFun σ :=
    ⟨σ.1 ≫ projectiveBundleBaseChange f F F' hF, by
      rw [Category.assoc, projectiveBundleBaseChange_comp_projectiveBundleToBase,
        ← Category.assoc, σ.2, Category.id_comp]⟩
  left_inv h := Subtype.ext ((isPullback_projectiveBundleBaseChange f F F' hF).lift_fst _ _ _)
  right_inv σ := Subtype.ext ((isPullback_projectiveBundleBaseChange f F F' hF).hom_ext
    ((isPullback_projectiveBundleBaseChange f F F' hF).lift_fst _ _ _)
    (((isPullback_projectiveBundleBaseChange f F F' hF).lift_snd _ _ _).trans σ.2.symm))

/-- The morphism over `f` corresponding to a section `σ` of `𝐏(F') ⟶ T` is the composite of `σ`
with the base-change comparison `𝐏(F') ⟶ 𝐏(F)`. -/
@[simp] theorem overMorphismEquivSection_symm_apply_coe
    (σ : { σ : T ⟶ projectiveBundle T F' // σ ≫ projectiveBundleToBase T F' = 𝟙 T }) :
    ((overMorphismEquivSection F' hF).symm σ).1 =
      σ.1 ≫ projectiveBundleBaseChange f F F' hF :=
  rfl

namespace TautologicalDatum

/-! ### The invertible quotient a morphism over the base carries -/

/-- **The tautological quotient map pulled back along a morphism over the base**, read as a map
out of `f^*F`. This is `TautologicalDatum.pullbackQuotientMap` with the section replaced by an
arbitrary morphism `h` with `h ≫ π = f`: the comparison isomorphisms identify `f^*F` with
`h^*π^*F`, which maps onto `h^*𝒪(1)`. -/
def overQuotientMap (D : TautologicalDatum X F) (h : T ⟶ projectiveBundle X F)
    (hh : h ≫ projectiveBundleToBase X F = f) :
    (Scheme.Modules.pullback f).obj F ⟶ (Scheme.Modules.pullback h).obj D.twist :=
  (Scheme.Modules.pullbackCongr hh).inv.app F ≫
    (Scheme.Modules.pullbackComp h (projectiveBundleToBase X F)).inv.app F ≫
    (Scheme.Modules.pullback h).map D.univ

/-- **The pulled-back tautological quotient map is surjective.** The two comparisons are
isomorphisms and `Scheme.Modules.pullback h`, being a left adjoint, preserves epimorphisms. -/
instance epi_overQuotientMap (D : TautologicalDatum X F) (h : T ⟶ projectiveBundle X F)
    (hh : h ≫ projectiveBundleToBase X F = f) : Epi (D.overQuotientMap h hh) := by
  have := D.epi_univ
  unfold overQuotientMap
  infer_instance

/-- **The invertible quotient of `F'` carried by a morphism `T ⟶ 𝐏(F)` over the base**: the pullback
`h^*𝒪(1)` of the tautological module, with the pulled-back tautological surjection read out of `F'`
through its identification with `f^*F`. -/
def overQuotient (D : TautologicalDatum X F) (h : T ⟶ projectiveBundle X F)
    (hh : h ≫ projectiveBundleToBase X F = f) : InvertibleQuotient T F' where
  L := (Scheme.Modules.pullback h).obj D.twist
  invertible :=
    @DCAG.Modules.isInvertible_pullback _ _ h D.twist D.invertible
  q := hF.hom ≫ D.overQuotientMap h hh
  epi := inferInstance

omit [SheafOfModules.IsQuasicoherent F'] in
/-- The quotient map of `TautologicalDatum.overQuotient` is the identification `F' ≅ f^*F`
followed by `TautologicalDatum.overQuotientMap`. -/
@[simp] theorem overQuotient_q (D : TautologicalDatum X F) (h : T ⟶ projectiveBundle X F)
    (hh : h ≫ projectiveBundleToBase X F = f) :
    (D.overQuotient F' hF h hh).q = hF.hom ≫ D.overQuotientMap h hh :=
  rfl

/-! ### The mapping-in property at every test scheme -/

/-- **Tag 0B3V's bijection at every base change of the bundle**: for every scheme over `X` and
every quasi-coherent module on it identified with the pullback of `F`, the base-changed
tautological datum is universal.

This is the hypothesis under which Tag 01O4's mapping-in property is available below. It is
strictly more than `TautologicalDatum.IsUniversal`, which is the property at the base alone, and
the implementation notes of
`SchemeTheory.Divisors.ProjectiveBundle.TautologicalBaseChange` record why the latter
cannot be made to give it: sections of `π'` are `T`-points of `𝐏(F')`, not `X`-points of
`𝐏(F)`. -/
class IsUniversalOver (D : TautologicalDatum X F) : Prop where
  /-- **Universality of the tautological datum after every base change**: for every scheme over `X`
  and every quasi-coherent module on it identified with the pullback of `F`, the base-changed
  tautological datum is universal.

  This is more than `TautologicalDatum.IsUniversal`, which concerns the sections of `𝐏(F) ⟶ X` only.
  -/
  isUniversal_baseChange : ∀ {T : Scheme.{u}} (f : T ⟶ X) (F' : T.Modules) [F'.IsQuasicoherent]
    (hF : F' ≅ (Scheme.Modules.pullback f).obj F), (D.baseChange f F F' hF).IsUniversal

/-- If `D` is universal over every test scheme, then its base change along `f` is universal. -/
instance isUniversal_baseChange_of_isUniversalOver (D : TautologicalDatum X F)
    [D.IsUniversalOver] : (D.baseChange f F F' hF).IsUniversal :=
  IsUniversalOver.isUniversal_baseChange f F' hF

/-- **The morphisms to a projective bundle over `f : T ⟶ X`**: the morphisms `T ⟶ 𝐏(F)` over `X`
with composite `f` are the invertible quotients of `f^*F`, up to isomorphism of the quotient module
([Stacks, Tag 01O4]).

It is the bijection `DCAG.RelativeProj.overMorphismEquivSection` with the sections of `𝐏(F') ⟶ T`,
followed by the bijection of these with the invertible quotients of `F'`,
`DCAG.RelativeProj.TautologicalDatum.sectionsEquivInvertibleQuotients`. -/
def overMorphismEquivInvertibleQuotients (D : TautologicalDatum X F) [D.IsUniversalOver] :
    { h : T ⟶ projectiveBundle X F // h ≫ projectiveBundleToBase X F = f } ≃
      InvertibleQuotientClass T F' :=
  (overMorphismEquivSection F' hF).trans
    (D.baseChange f F F' hF).sectionsEquivInvertibleQuotients

/-- **The morphism `T ⟶ 𝐏(F)` over `X` classified by an invertible quotient of `f^*F`.** -/
def classifyingMorphismOver (D : TautologicalDatum X F) [D.IsUniversalOver]
    (Q : InvertibleQuotient T F') :
    { h : T ⟶ projectiveBundle X F // h ≫ projectiveBundleToBase X F = f } :=
  (D.overMorphismEquivInvertibleQuotients F' hF).symm
    (Quotient.mk (invertibleQuotientSetoid T F') Q)

/-- **The classifying morphism induces the class it was built from.** -/
theorem overMorphismEquivInvertibleQuotients_classifyingMorphismOver
    (D : TautologicalDatum X F) [D.IsUniversalOver] (Q : InvertibleQuotient T F') :
    D.overMorphismEquivInvertibleQuotients F' hF (D.classifyingMorphismOver F' hF Q) =
      Quotient.mk (invertibleQuotientSetoid T F') Q :=
  (D.overMorphismEquivInvertibleQuotients F' hF).apply_symm_apply _

/-- **A morphism over the base is determined by the quotient it induces.** -/
theorem eq_of_overMorphismEquivInvertibleQuotients_eq (D : TautologicalDatum X F)
    [D.IsUniversalOver]
    (h h' : { h : T ⟶ projectiveBundle X F // h ≫ projectiveBundleToBase X F = f })
    (hq : D.overMorphismEquivInvertibleQuotients F' hF h =
      D.overMorphismEquivInvertibleQuotients F' hF h') : h = h' :=
  (D.overMorphismEquivInvertibleQuotients F' hF).injective hq

/-! ### An inhabitant -/

/-- **Every tautological datum over a scheme with no points is universal over every test
scheme.** A scheme with a morphism to a scheme with no points has no points either, so the
base-changed datum falls under `TautologicalDatum.isUniversal_of_isEmpty`. This is as degenerate
as the inhabitant of `TautologicalDatum.IsUniversal` in
`SchemeTheory.Divisors.ProjectiveBundle.Universal` and for the same reason, but it shows
that nothing above is vacuous. -/
instance isUniversalOver_of_isEmpty [IsEmpty X] (D : TautologicalDatum X F) :
    D.IsUniversalOver where
  isUniversal_baseChange f _ _ _ :=
    have : IsEmpty _ := ⟨fun t => isEmptyElim (α := X) (f.base t)⟩
    TautologicalDatum.isUniversal_of_isEmpty _

end TautologicalDatum

end DCAG.RelativeProj

end
