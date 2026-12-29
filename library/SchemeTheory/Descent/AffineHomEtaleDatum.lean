/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineHomEtaleDatum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineSourceEtaleDescent
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# The descent datum of an affine morphism, from presheaves to rings

`AlgebraicGeometry.Space.IsEffectiveDescentAlongSurjectiveEtale B S hS P` quantifies over a
Cartesian square `IsPullback m r f (yoneda.map q ≫ h)` of presheaves on the big fppf site of `S`,
with `h` out of a representable presheaf and `q : c ⟶ a` a surjective étale morphism of the site;
after `AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_of_affineBase_affineSource`
both `a` and `c` may be assumed affine. At `P = AlgebraicGeometry.IsAffineHom` the proof of Stacks
0245 then reads the square as a descent datum of *rings* along the faithfully flat map
`Γ(a) → Γ(c)` and feeds it to effective descent for algebras,
`ModuleCat.bijective_productMap_descentInvariants`. This file is that translation.

It is carried out in two steps, which are independent of one another.

*From presheaves to schemes.* The hypothesis `(P.inverseImage _).presheaf r` says in particular
that `r` is representable, so the source `A₀` of the datum is `yoneda.obj v` for an object `v` of
the site which is affine over `c`, Stacks 01S6. The descent datum itself — the isomorphism
`φ` between the two base changes of `v` to `c ×_a c` — is *not* extra data: both base changes are
base changes of the same morphism `f` along the same morphism `yoneda.map (pr₁ ≫ q) ≫ h` of
presheaves, because `pr₁ ≫ q = pr₂ ≫ q`, so the comparison isomorphism of
`CategoryTheory.IsPullback.isoIsPullback` is available and is unique. That is
`AlgebraicGeometry.Space.exists_affineDescentDatum_of_isPullback`, whose statement mentions no
rings at all: it produces `v`, the morphism `w : v ⟶ c`, and the isomorphism `φ` between
`v ×_a c` and `c ×_a v` over `c ×_a c`.

*From schemes to rings.* A Cartesian square of affine schemes becomes a pushout square of rings,
`AlgebraicGeometry.isPushout_appTop_of_isPullback`, and a pushout of `Γ(c) ← Γ(a) → Γ(v)` in
`CommRingCat` is the tensor product, `CommRingCat.isPushout_tensorProduct`. Comparing the two
presentations turns `φ` into an isomorphism of `Γ(a)`-algebras
`Γ(v) ⊗[Γ(a)] Γ(c) ≃ Γ(c) ⊗[Γ(a)] Γ(v)`, and the two compatibilities of `φ` with the projections
turn into the single equation `τ (algebraMap a b ⊗ b') = b ⊗ algebraMap a b'` which says that `τ`
is an isomorphism over `Γ(c) ⊗[Γ(a)] Γ(c)`. That is
`AlgebraicGeometry.exists_transition_of_isPushout` and its geometric form
`AlgebraicGeometry.exists_transition_of_isPullback`.

## Main results

* `AlgebraicGeometry.Space.exists_descentIso_of_isPullback` is the comparison isomorphism on its
  own: two morphisms `d ⟶ c` of the site which agree after `q` have isomorphic base changes of
  the datum, compatibly with the projection to `d`.

## Implementation notes

The object representing `A₀` is produced as `hr.rep.pullback (𝟙 (yoneda.obj c))`, the base change
of the datum along the identity; `AlgebraicGeometry.Space.descentObjIso` is the resulting
isomorphism `A₀ ≅ yoneda.obj v`. Taking the base change along the identity rather than naming a
representing object directly is what makes the two base changes to `c ×_a c` be *the same
construction* applied to `pr₁` and to `pr₂`, which is what the comparison isomorphism needs.

The Cartesian squares produced here are squares over `w ≫ q` and `q`, i.e. they present the base
changes as `v ×_a c` and `c ×_a v` rather than as `v ×_c (c ×_a c)`. The two agree, and the form
over `a` is the one the ring translation needs, since it is the one whose pushout of rings is a
tensor product over `Γ(a)` with no further base change. The passage between them is
`CategoryTheory.IsPullback.paste_horiz` against the Cartesian square of `c ×_a c` itself.

The cocycle condition is **not** produced here. It is the one part of the datum which does not
follow from the two compatibilities of `φ` with the projections: it holds in this situation only
because `φ` is the canonical comparison of two base changes of `f`, not merely some isomorphism
over `c ×_a c`. In the form in which it is still owed it is the hypothesis `hkey` of
`ModuleCat.bijective_productMap_descentInvariants_of_unitCoassoc`: coassociativity of the coaction
`σ b = τ (b ⊗ 1)`, a single equation of ring homomorphisms `Γ(v) → Γ(c) ⊗ (Γ(c) ⊗ Γ(v))`. On the
geometric side both of its sides are `Γ` of a morphism `c ×_a (c ×_a v) ⟶ v`, so one triple fibre
product has to be compared with one triple tensor product, rather than three with three; and the
equation of the two morphisms is again uniqueness of the comparison of two base changes of `f`,
now along the three projections `c ×_a c ×_a c ⟶ c`, which all agree after `q`.

## References

* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
* [Stacks Project, Tag 023G](https://stacks.math.columbia.edu/tag/023G)
* [Stacks Project, Tag 01S6](https://stacks.math.columbia.edu/tag/01S6)
* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct CommRingCat

namespace AlgebraicGeometry

/-! ### The transition isomorphism of an algebra descent datum -/

/-- The isomorphism of rings of global sections induced by an isomorphism of schemes. -/
noncomputable def Scheme.appTopIso {X Y : Scheme.{u}} (e : X ≅ Y) : Γ(X, ⊤) ≅ Γ(Y, ⊤) where
  hom := e.inv.appTop
  inv := e.hom.appTop
  hom_inv_id := by rw [← Scheme.Hom.comp_appTop, e.hom_inv_id]; simp
  inv_hom_id := by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id]; simp

/-! ### The scheme-level descent datum of a presheaf-level one -/

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {a c : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} {q : c ⟶ a}
    {A₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A₀ ⟶ X} {r : A₀ ⟶ yoneda.obj c}

/-- **The source of a representable descent datum is representable.** If `r : A₀ ⟶ yoneda.obj c`
is representable then `A₀` is the presheaf represented by the base change of the datum along the
identity of `yoneda.obj c`.

The representing object is produced in this form, rather than by naming one directly, so that the
two base changes to `c ×_a c` of
`AlgebraicGeometry.Space.exists_affineDescentDatum_of_isPullback` are the same construction
applied to the two projections. -/
noncomputable def descentObjIso (hrep : yoneda.relativelyRepresentable r) :
    A₀ ≅ yoneda.obj (hrep.pullback (𝟙 (yoneda.obj c))) :=
  (IsPullback.id_horiz r).isoIsPullback A₀ (yoneda.obj c) (hrep.isPullback (𝟙 _))

/-- The isomorphism `AlgebraicGeometry.Space.descentObjIso` lies over `c`: followed by the
projection `hrep.snd (𝟙 _)` of the representing object to `c`, it is `r`. -/
@[simp]
lemma descentObjIso_hom_comp (hrep : yoneda.relativelyRepresentable r) :
    (descentObjIso hrep).hom ≫ yoneda.map (hrep.snd (𝟙 (yoneda.obj c))) = r :=
  (IsPullback.id_horiz r).isoIsPullback_hom_snd _ _ (hrep.isPullback (𝟙 _))

/-- **The base change of a representable descent datum along a morphism of the site is a Cartesian
square of the site.** The base change of `r` along `yoneda.map g` for `g : d ⟶ c`, which is an
object of the site because `r` is representable, is the fibre product of `d` with the representing
object of `A₀` over `c`. -/
theorem isPullback_descentBaseChange (hrep : yoneda.relativelyRepresentable r)
    {d : BigFppfOver B S hS} (g : d ⟶ c) :
    IsPullback (yoneda.preimage (hrep.fst (yoneda.map g) ≫ (descentObjIso hrep).hom))
      (hrep.snd (yoneda.map g)) (hrep.snd (𝟙 (yoneda.obj c))) g := by
  have sq2 : IsPullback (descentObjIso hrep).hom r
      (yoneda.map (hrep.snd (𝟙 (yoneda.obj c)))) (𝟙 (yoneda.obj c)) :=
    IsPullback.of_horiz_isIso ⟨by rw [descentObjIso_hom_comp, Category.comp_id]⟩
  have hp := (hrep.isPullback (yoneda.map g)).paste_horiz sq2
  rw [Category.comp_id] at hp
  refine IsPullback.of_map_of_faithful yoneda ?_
  rwa [Functor.map_preimage]

/-- **The comparison isomorphism of a descent datum.** Let `m, r` present `A₀` as the base change
of `f` along `yoneda.map q ≫ h` with `r` representable, and let `g₁, g₂ : d ⟶ c` be two morphisms
of the site which agree after `q`. Then the two base changes of the datum along `g₁` and `g₂` are
isomorphic over `d`.

This is the descent datum of Stacks 0245: it is not extra data, because both base changes are base
changes of the *same* morphism `f` along the *same* morphism `yoneda.map (g₁ ≫ q) ≫ h` of
presheaves, so `CategoryTheory.IsPullback.isoIsPullback` applies. -/
theorem exists_descentIso_of_isPullback (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hrep : yoneda.relativelyRepresentable r)
    {d : BigFppfOver B S hS} (g₁ g₂ : d ⟶ c) (hg : g₁ ≫ q = g₂ ≫ q) :
    ∃ φ : hrep.pullback (yoneda.map g₁) ≅ hrep.pullback (yoneda.map g₂),
      φ.hom ≫ hrep.snd (yoneda.map g₂) = hrep.snd (yoneda.map g₁) := by
  have big : ∀ g : d ⟶ c,
      IsPullback (hrep.fst (yoneda.map g) ≫ m)
        (yoneda.map (hrep.snd (yoneda.map g))) f (yoneda.map g ≫ yoneda.map q ≫ h) :=
    fun g => (hrep.isPullback (yoneda.map g)).paste_horiz sq
  have hcond : yoneda.map g₁ ≫ yoneda.map q ≫ h = yoneda.map g₂ ≫ yoneda.map q ≫ h := by
    rw [← Category.assoc, ← Functor.map_comp, hg, Functor.map_comp, Category.assoc]
  have e1 : IsPullback (hrep.fst (yoneda.map g₁) ≫ m)
      (yoneda.map (hrep.snd (yoneda.map g₁))) f (yoneda.map g₂ ≫ yoneda.map q ≫ h) :=
    hcond ▸ big g₁
  set θ := e1.isoIsPullback X (yoneda.obj d) (big g₂) with hθ
  have hθs : θ.hom ≫ yoneda.map (hrep.snd (yoneda.map g₂))
      = yoneda.map (hrep.snd (yoneda.map g₁)) := e1.isoIsPullback_hom_snd _ _ (big g₂)
  set pre := yoneda.preimage θ.hom with hpre
  have hmap : yoneda.map pre = θ.hom := yoneda.map_preimage _
  have hiso : IsIso pre := by
    have h' : IsIso (yoneda.map pre) := by rw [hmap]; infer_instance
    exact isIso_of_reflects_iso _ yoneda
  refine ⟨asIso pre, yoneda.map_injective ?_⟩
  rw [Functor.map_comp, asIso_hom, hmap, hθs]

/-- **The presheaf-level datum of a representable morphism is a scheme-level descent datum.**
Let `f : X ⟶ Y` be a morphism of presheaves on the big fppf site of `S`, let
`h : yoneda.obj a ⟶ Y`, let `q : c ⟶ a` be a morphism of the site, and let `m, r` present `A₀`
as the base change of `f` along `yoneda.map q ≫ h`, with `r` representable by morphisms with
`P`. Then there are an object `v` of the site, a morphism `w : v ⟶ c` with `P`, an isomorphism
`A₀ ≅ yoneda.obj v` identifying `r` with `w`, and a descent datum on `w`: an isomorphism `φ`
between the fibre products `v ×_a c` and `c ×_a v` lying over `c ×_a c`.

This is the first half of the proof of Stacks 0245, and nothing in it is particular to the
affine case: the datum `(V, φ)` is read off from the Cartesian square, with `φ` the comparison
isomorphism `AlgebraicGeometry.Space.exists_descentIso_of_isPullback`. The affine case
`AlgebraicGeometry.Space.exists_affineDescentDatum_of_isPullback` only adds that `v` is then an
affine scheme, and the quasi-affine case
`AlgebraicGeometry.Space.exists_quasiAffineDescentAction_of_isPullback` of
`DCAG.AlgebraicGeometry.Descent.QuasiAffineHomDescentCocycle` adds nothing at all. -/
theorem exists_descentDatum_of_isPullback {P : MorphismProperty Scheme.{u}}
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hr : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf r) :
    ∃ (v : BigFppfOver B S hS) (w : v ⟶ c) (e : A₀ ≅ yoneda.obj v),
      P ((BigFppfOver.toScheme B S hS).map w) ∧
      e.hom ≫ yoneda.map w = r ∧
      ∃ (P₁ P₂ : BigFppfOver B S hS) (π₁ : P₁ ⟶ v) (π₂ : P₁ ⟶ c)
        (ρ₁ : P₂ ⟶ c) (ρ₂ : P₂ ⟶ v) (φ : P₁ ≅ P₂),
        IsPullback π₁ π₂ (w ≫ q) q ∧ IsPullback ρ₁ ρ₂ q (w ≫ q) ∧
        φ.hom ≫ ρ₁ = π₁ ≫ w ∧ φ.hom ≫ ρ₂ ≫ w = π₂ := by
  have hrep := hr.rep
  have hsq : IsPullback (pullback.fst q q) (pullback.snd q q) q q := IsPullback.of_hasPullback q q
  have b₁ := isPullback_descentBaseChange hrep (pullback.fst q q)
  have b₂ := isPullback_descentBaseChange hrep (pullback.snd q q)
  obtain ⟨φ, hφ⟩ := exists_descentIso_of_isPullback sq hrep (pullback.fst q q)
    (pullback.snd q q) pullback.condition
  refine ⟨_, hrep.snd (𝟙 (yoneda.obj c)), descentObjIso hrep,
    hr.property_snd (𝟙 (yoneda.obj c)), descentObjIso_hom_comp hrep,
    _, _, _, _, _, _, φ, (b₁.flip.paste_horiz hsq.flip).flip, b₂.flip.paste_horiz hsq, ?_, ?_⟩
  · rw [← Category.assoc, hφ, b₁.w]
  · rw [b₂.w, ← Category.assoc, hφ]

end Space

end AlgebraicGeometry

end
