/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.RegularMorphism
public import StacksFrontier.AlgebraicGeometry.Properties.Regular
public import StacksFrontier.RingTheory.Regular.RegularRingHom
import FourierMukai.Tags.Attribute
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.LocalRing
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularMorphism.Characterization
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularMorphism.FppfLocalTarget
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FibreStalk
import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
import StacksFrontier.RingTheory.RegularLocalRing.FlatLocalHom

/-!
# Regular morphisms of locally Noetherian schemes

A morphism of schemes is regular if it is flat with geometrically regular fibres.  This is
AxiomMath's `AlgebraicGeometry.Scheme.Hom.IsRegular` ([Stacks, Tag 07R7]).  Here are the dimension
formula at a point of the source, the ascent of regularity, the base change, and the comparison with
regular homomorphisms of rings.

## Main results

* `AlgebraicGeometry.isRegular_specMap_iff`: the morphism of spectra of a homomorphism to a
  Noetherian ring is regular if and only if the homomorphism is.
* `AlgebraicGeometry.ringKrullDim_stalk_eq_add_of_flat`: the dimension formula.
* `AlgebraicGeometry.Scheme.Hom.IsRegular.isRegularLocalRing_stalk_quotient`: the local rings of the
  fibres are regular.
* `AlgebraicGeometry.Scheme.Hom.IsRegular.isRegular_source`: the source is regular if the target is.
* `AlgebraicGeometry.Scheme.Hom.IsRegular.of_isPullback`: base change by a morphism locally of
  finite type.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.25 and
  Reminder 9.26.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 00ON, 031E, 07BZ, 07C1, 07R7 and 07R8.
-/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace AlgebraicGeometry

/-- The local ring at a point at which a scheme over a field is geometrically regular is regular. -/
theorem IsGeometricallyRegularAt.isRegularLocalRing_stalk {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} {x : X} (h : IsGeometricallyRegularAt f x) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  let g : Spec (.of k) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k))
  have hg : g = 𝟙 _ := Spec.map_id _
  have : IsIso g := hg ▸ inferInstance
  obtain ⟨x', rfl⟩ := (pullback.fst f g).surjective x
  have := h k x' rfl
  exact .of_ringEquiv (asIso ((pullback.fst f g).stalkMap x')).commRingCatIsoToRingEquiv.symm

private theorem isRegular_iff_forall_isRegularLocalRing_stalk {X : Scheme.{u}} :
    IsRegular X ↔ IsLocallyNoetherian X ∧ ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) :=
  (isRegular_tfae X).out 1 2

variable {X Y : Scheme.{u}} {p : X ⟶ Y}

/-- **Reminder 9.26** (`remind:vanishing-regular`), the dimension formula
(`eq:vanishing-dimension-formula`).

Source statement: "Let $p\colon Y^\prime \to Y$ be a regular morphism of Noetherian schemes and
$y^\prime$ a point of $Y^\prime$.  Set $y := p(y^\prime)$.  [...]  we have
$\dim\mathcal{O}_{Y^\prime,y^\prime} = \dim\mathcal{O}_{Y,y} +
\dim(\mathcal{O}_{Y^\prime,y^\prime}/\mathfrak{m}_y\mathcal{O}_{Y^\prime,y^\prime})$."

It holds for a flat morphism of locally Noetherian schemes.  It is AxiomMath's
`AlgebraicGeometry.ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat` ([Stacks, Tag 00ON])
with the local ring of the fibre written as a quotient. -/
@[paper Lan26m "remind:vanishing-regular" "(dimension formula)"]
theorem ringKrullDim_stalk_eq_add_of_flat [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Flat p]
    (x : X) : ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (p x)) +
      ringKrullDim (X.presheaf.stalk x ⧸
        (maximalIdeal (Y.presheaf.stalk (p x))).map (p.stalkMap x).hom) := by
  rw [ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat p x,
    ringKrullDim_eq_of_ringEquiv (quotientStalkEquivFiberStalk p x)]

namespace Scheme.Hom.IsRegular

/-- A regular morphism is flat. -/
theorem flat (hp : p.IsRegular) : Flat p :=
  (isRegular_iff_flat_and_geometricallyRegularFibers p).1 hp |>.1

/-- **Reminder 9.26** (`remind:vanishing-regular`), the local rings of the fibres.

Source statement: "The ring $\mathcal{O}_{Y^\prime,y^\prime}/\mathfrak{m}_y
\mathcal{O}_{Y^\prime,y^\prime}$ is regular because it is a local ring of the fiber of $p$ over
$y$." -/
@[paper Lan26m "remind:vanishing-regular" "(local rings of the fibers)"]
theorem isRegularLocalRing_stalk_quotient (hp : p.IsRegular) (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x ⧸
      (maximalIdeal (Y.presheaf.stalk (p x))).map (p.stalkMap x).hom) :=
  have := (hp x).2.isRegularLocalRing_stalk
  .of_ringEquiv (quotientStalkEquivFiberStalk p x).symm

/-- If the local ring at the image of a point under a regular morphism is regular, then so is the
local ring at the point.  By AxiomMath's `isRegularLocalRing_of_flat_of_closedFibre`
([Stacks, Tag 031E]). -/
theorem isRegularLocalRing_stalk [IsLocallyNoetherian X] (hp : p.IsRegular) (x : X)
    (h : IsRegularLocalRing (Y.presheaf.stalk (p x))) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  have := hp.flat
  algebraize [(p.stalkMap x).hom]
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (p x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (p.stalkMap x).hom)
  exact isRegularLocalRing_of_flat_of_closedFibre _ _ h (hp.isRegularLocalRing_stalk_quotient x)
    (Flat.stalkMap p x)

/-- **Reminder 9.26** (`remind:vanishing-regular`), ascent of regularity.

Source statement: "If $Y$ is regular, then so is $Y^\prime$." -/
@[paper Lan26m "remind:vanishing-regular" "(ascent of regularity)"]
theorem isRegular_source [IsLocallyNoetherian X] (hp : p.IsRegular)
    (hY : AlgebraicGeometry.IsRegular Y) : AlgebraicGeometry.IsRegular X :=
  isRegular_iff_forall_isRegularLocalRing_stalk.2 ⟨inferInstance, fun x ↦
    hp.isRegularLocalRing_stalk x ((isRegular_iff_forall_isRegularLocalRing_stalk.1 hY).2 _)⟩

/-- **Reminder 9.26** (`remind:vanishing-regular`), base change.

Source statement: "The base change of $p$ by a morphism locally of finite type is regular."

Only the source of `p` has to be locally Noetherian.  The fibres are AxiomMath's
`AlgebraicGeometry.isGeometricallyRegular_fiber_iff_of_isPullback`. -/
@[paper Lan26m "remind:vanishing-regular" "(base change)"]
theorem of_isPullback {X' Y' : Scheme.{u}} {q : X' ⟶ Y'} {g' : X' ⟶ X} {g : Y' ⟶ Y}
    [IsLocallyNoetherian X] [LocallyOfFiniteType g] (h : IsPullback g' q p g)
    (hp : p.IsRegular) : q.IsRegular := by
  obtain ⟨_, hf⟩ := (isRegular_iff_flat_and_geometricallyRegularFibers p).1 hp
  refine (isRegular_iff_flat_and_geometricallyRegularFibers q).2
    ⟨MorphismProperty.of_isPullback h ‹Flat p›, fun y ↦ ?_⟩
  have := isLocallyNoetherian_fiber p (g y)
  exact (isGeometricallyRegular_fiber_iff_of_isPullback h y this).2 (hf _)

end Scheme.Hom.IsRegular

private theorem isRegularRingHom_iff_of_comp_eq {A B A' B' : Type u} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] {f : A →+* B} {g : A' →+* B'} (e : A ≃+* A') (e' : B ≃+* B')
    (h : ∀ a, e' (f a) = g (e a)) : IsRegularRingHom f ↔ IsRegularRingHom g := by
  algebraize [f, g]
  refine ⟨Stacks.RegularRingHom.isRegularRingHom_of_ringEquiv e e' h,
    Stacks.RegularRingHom.isRegularRingHom_of_ringEquiv e.symm e'.symm fun a ↦ ?_⟩
  rw [RingEquiv.symm_apply_eq]
  exact ((h _).trans (congrArg g (e.apply_symm_apply a))).symm

/-- **Definition 9.25** (`def:vanishing-regular`), regular morphisms and regular homomorphisms.

Source statement: "A morphism $p\colon Y^\prime \to Y$ of Noetherian schemes is regular if it is
flat with geometrically regular fibers.  Similarly, a homomorphism of Noetherian rings is regular if
the corresponding morphism of spectra is regular."

The first notion is AxiomMath's `AlgebraicGeometry.Scheme.Hom.IsRegular` ([Stacks, Tag 07R7]); by
`AlgebraicGeometry.Scheme.Hom.isRegular_iff_flat_and_geometricallyRegularFibers` it is the printed
one.  AxiomMath's `IsRegularRingHom` ([Stacks, Tag 07BZ]) is defined by the fibre rings, and this
theorem says that it is the second notion. -/
@[paper Lan26m "def:vanishing-regular"]
theorem isRegular_specMap_iff {R R' : CommRingCat.{u}} [IsNoetherianRing R'] (φ : R ⟶ R') :
    (Spec.map φ).IsRegular ↔ IsRegularRingHom φ.hom := by
  have h := (Spec.map φ).regular_tfae fun y ↦ isLocallyNoetherian_fiber _ y
  have ht : (⊤ : (Spec R').Opens) ≤ Spec.map φ ⁻¹ᵁ ⊤ := (Scheme.Hom.preimage_top _).ge
  have e : IsRegularRingHom ((Spec.map φ).appLE ⊤ ⊤ ht).hom ↔ IsRegularRingHom φ.hom := by
    refine isRegularRingHom_iff_of_comp_eq (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
      (Scheme.ΓSpecIso R').commRingCatIsoToRingEquiv fun a ↦ ?_
    have h' : (Spec.map φ).appLE ⊤ ⊤ ht ≫ (Scheme.ΓSpecIso R').hom =
        (Scheme.ΓSpecIso R).hom ≫ φ :=
      (congrArg (· ≫ _) (Spec.map φ).app_eq_appLE.symm).trans (Scheme.ΓSpecIso_naturality φ)
    exact ConcreteCategory.congr_hom h' a
  have h₁ := h.out 1 3 rfl rfl
  have h₂ := h.out 1 5 rfl rfl
  rw [← e]
  refine ⟨fun hφ ↦ h₁.1 hφ ⊤ (isAffineOpen_top _) ⊤ (isAffineOpen_top _) ht, fun hφ ↦ h₂.2
    ⟨PUnit, fun _ ↦ ⊤, by simp [TopologicalSpace.IsOpenCover], fun _ ↦ isAffineOpen_top _,
      fun _ ↦ ⟨PUnit, fun _ ↦ ⊤, by simp, fun _ ↦ isAffineOpen_top _, fun _ ↦ hφ⟩⟩⟩

end AlgebraicGeometry
