/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Unramified/Local.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Unramified.Properties
public import SchemeTheory.MorphismsOfSchemes.RingHomPropertyCovers
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Unramified morphisms and open covers

Being unramified, and being G-unramified, can be checked on all compatible affine opens, on open
covers and on affine open covers.

## Main results

* `AlgebraicGeometry.unramified_tfae`: the characterizations of unramified morphisms.
* `AlgebraicGeometry.gUnramified_tfae`: the characterizations of G-unramified morphisms.

## References

* [Stacks Project, Tag 02G6](https://stacks.math.columbia.edu/tag/02G6)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Being unramified is a local property of ring maps. -/
public theorem unramified_ringHom_propertyIsLocal : RingHom.PropertyIsLocal
    (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) =>
      letI := g.toAlgebra; Algebra.Unramified R S) := by
  let Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop := fun
      {R S} _ _ g => let := g.toAlgebra; Algebra.Unramified R S
  let Q' : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop :=
      fun g => RingHom.FormallyUnramified g ∧ RingHom.FiniteType g
  have e : @Q = @Q' := by
    funext R S iR iS g
    let := g.toAlgebra
    exact propext ⟨fun h => ⟨h.formallyUnramified, h.finiteType⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  change RingHom.PropertyIsLocal Q
  rw [e]
  exact RingHom.FormallyUnramified.propertyIsLocal.and RingHom.finiteType_isLocal

/-- Unramified ring maps are stable under precomposition with a localization at one element. -/
public theorem unramified_ringHom_stableUnderCompositionWithLocalizationAwaySource :
    RingHom.StableUnderCompositionWithLocalizationAwaySource
      (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) =>
        letI := g.toAlgebra; Algebra.Unramified R S) := by
  intro R S T iR iS iT a r hloc g hg
  let := g.toAlgebra
  let : Algebra R T := (g.comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.Unramified R S := Algebra.Unramified.of_isLocalization_Away r
  exact Algebra.Unramified.comp R S T

/-- A morphism of schemes is unramified if and only if its ring maps on affine opens are. -/
public lemma unramified_iff_affineLocally {X S : Scheme.{u}} (f : X ⟶ S) :
    Unramified f ↔
      affineLocally (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) =>
        letI := g.toAlgebra; Algebra.Unramified R S) f := by
  let Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop := fun
      {R S} _ _ g => let := g.toAlgebra; Algebra.Unramified R S
  let : HasRingHomProperty (affineLocally Q) Q := ⟨unramified_ringHom_propertyIsLocal, rfl⟩
  rw [unramified_iff, HasRingHomProperty.iff_exists_appLE (P := affineLocally Q)
    unramified_ringHom_stableUnderCompositionWithLocalizationAwaySource]
  constructor
  · intro h x
    obtain ⟨U, hU, hx, V, hV, e, he⟩ := h x
    exact ⟨⟨V, hV⟩, ⟨U, hU⟩, hx, e, he⟩
  · intro h x
    obtain ⟨U, V, hx, e, he⟩ := h x
    exact ⟨V.1, V.2, hx, U.1, U.2, e, he⟩

/-- A morphism of schemes is unramified if and only if its ring maps on affine opens are formally
unramified and of finite type. -/
public instance hasRingHomProperty_unramified :
    HasRingHomProperty (fun {X S : Scheme.{u}} (f : X ⟶ S) ↦ Unramified f)
      (fun {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) ↦
        f.FormallyUnramified ∧ f.FiniteType) := by
  refine ⟨RingHom.FormallyUnramified.propertyIsLocal.and RingHom.finiteType_isLocal, ?_⟩
  ext X S f
  rw [unramified_iff_affineLocally]
  simp only [affineLocally_iff_forall_isAffineOpen]
  constructor
  · intro h U hU V hV e
    let : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
    have hu := h hU hV e
    exact ⟨RingHom.formallyUnramified_algebraMap.mpr hu.formallyUnramified,
      RingHom.finiteType_algebraMap.mpr hu.finiteType⟩
  · intro h U hU V hV e
    let : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
    have hu := h hU hV e
    exact ⟨RingHom.formallyUnramified_algebraMap.mp hu.1,
      RingHom.finiteType_algebraMap.mp hu.2⟩


/-- **Stacks 02G6, for unramified morphisms.** For a morphism of schemes `f : X ⟶ S`, the following
are equivalent:
1. `f` is unramified;
2. for all affine opens `U` of `X` and `V` of `S` with `U ⊆ f⁻¹(V)`, the ring map `Γ(S, V) → Γ(X,
U)` is unramified;
3. there are an open cover of `S` and open covers of the preimages of its members such that the
restrictions of `f` are unramified;
4. there are such covers by affine opens with unramified ring maps. -/
@[stacks 02G6 "unramified characterization"]
public theorem unramified_tfae {X S : Scheme.{u}} (f : X ⟶ S) :
    List.TFAE [
      Unramified f,
      ∀ (U : X.Opens) (_ : IsAffineOpen U) (V : S.Opens) (_ : IsAffineOpen V)
        (hUV : U ≤ f ⁻¹ᵁ V),
        letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
        Algebra.Unramified Γ(S, V) Γ(X, U),
      ∃ (J : Type u) (V : J → S.Opens),
        IsOpenCover V ∧
          ∀ j, ∃ (I : Type u) (U : I → X.Opens)
            (hU : (⨆ i, U i) = f ⁻¹ᵁ V j),
            ∀ i, Unramified
              (f.resLE (V j) (U i) ((le_iSup U i).trans hU.le)),
      ∃ (J : Type u) (V : J → S.Opens),
        IsOpenCover V ∧
          (∀ j, IsAffineOpen (V j)) ∧
          ∀ j, ∃ (I : Type u) (U : I → X.Opens)
            (hU : (⨆ i, U i) = f ⁻¹ᵁ V j),
            (∀ i, IsAffineOpen (U i)) ∧
              ∀ i,
                let hUV : U i ≤ f ⁻¹ᵁ V j := (le_iSup U i).trans hU.le
                letI : Algebra Γ(S, V j) Γ(X, U i) := (f.appLE (V j) (U i) hUV).hom.toAlgebra
                Algebra.Unramified Γ(S, V j) Γ(X, U i)] := by
  let Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop :=
    fun {A B} _ _ g => letI := g.toAlgebra; Algebra.Unramified A B
  let P : MorphismProperty Scheme.{u} := fun _ _ f => Unramified f
  have hP : P = affineLocally Q :=
    MorphismProperty.ext _ _ fun _ _ f => unramified_iff_affineLocally f
  have : HasRingHomProperty P Q := ⟨unramified_ringHom_propertyIsLocal, hP⟩
  have : P.Respects @IsOpenImmersion := HasRingHomProperty.respects_isOpenImmersion (P := P)
    unramified_ringHom_stableUnderCompositionWithLocalizationAwaySource
  exact HasRingHomProperty.tfae_appLE P Q f

/-- Being G-unramified is a local property of ring maps. -/
public theorem gUnramified_ringHom_propertyIsLocal : RingHom.PropertyIsLocal
    (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) =>
      letI := g.toAlgebra; Algebra.GUnramified R S) := by
  let Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop := fun
      {R S} _ _ g => let := g.toAlgebra; Algebra.GUnramified R S
  let Q' : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop :=
      fun g => RingHom.FormallyUnramified g ∧ RingHom.FinitePresentation g
  have e : @Q = @Q' := by
    funext R S iR iS g
    let := g.toAlgebra
    exact propext ⟨fun h => ⟨h.formallyUnramified, h.finitePresentation⟩,
      fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  change RingHom.PropertyIsLocal Q
  rw [e]
  exact RingHom.FormallyUnramified.propertyIsLocal.and RingHom.finitePresentation_isLocal

/-- G-unramified ring maps are stable under precomposition with a localization at one element. -/
public theorem gUnramified_ringHom_stableUnderCompositionWithLocalizationAwaySource :
    RingHom.StableUnderCompositionWithLocalizationAwaySource
      (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) =>
        letI := g.toAlgebra; Algebra.GUnramified R S) := by
  intro R S T iR iS iT a r hloc g hg
  let := g.toAlgebra
  let : Algebra R T := (g.comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.GUnramified R S := Algebra.GUnramified.of_isLocalization_Away r
  exact Algebra.GUnramified.comp R S T

/-- A morphism of schemes is G-unramified if and only if its ring maps on affine opens are. -/
public lemma gUnramified_iff_affineLocally {X S : Scheme.{u}} (f : X ⟶ S) :
    GUnramified f ↔
      affineLocally (fun {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) =>
        letI := g.toAlgebra; Algebra.GUnramified R S) f := by
  let Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop := fun
      {R S} _ _ g => let := g.toAlgebra; Algebra.GUnramified R S
  let : HasRingHomProperty (affineLocally Q) Q := ⟨gUnramified_ringHom_propertyIsLocal, rfl⟩
  rw [gUnramified_iff, HasRingHomProperty.iff_exists_appLE (P := affineLocally Q)
    gUnramified_ringHom_stableUnderCompositionWithLocalizationAwaySource]
  constructor
  · intro h x
    obtain ⟨U, hU, hx, V, hV, e, he⟩ := h x
    exact ⟨⟨V, hV⟩, ⟨U, hU⟩, hx, e, he⟩
  · intro h x
    obtain ⟨U, V, hx, e, he⟩ := h x
    exact ⟨V.1, V.2, hx, U.1, U.2, e, he⟩

/-- A morphism of schemes is G-unramified if and only if its ring maps on affine opens are formally
unramified and of finite presentation. -/
@[ega "IV 17.3.1"]
public instance hasRingHomProperty_gUnramified :
    HasRingHomProperty (fun {X S : Scheme.{u}} (f : X ⟶ S) ↦ GUnramified f)
      (fun {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) ↦
        f.FormallyUnramified ∧ f.FinitePresentation) := by
  refine ⟨RingHom.FormallyUnramified.propertyIsLocal.and
    RingHom.finitePresentation_isLocal, ?_⟩
  ext X S f
  rw [gUnramified_iff_affineLocally]
  simp only [affineLocally_iff_forall_isAffineOpen]
  constructor
  · intro h U hU V hV e
    let : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
    have hu := h hU hV e
    exact ⟨RingHom.formallyUnramified_algebraMap.mpr hu.formallyUnramified,
      RingHom.finitePresentation_algebraMap.mpr hu.finitePresentation⟩
  · intro h U hU V hV e
    let : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
    have hu := h hU hV e
    exact ⟨RingHom.formallyUnramified_algebraMap.mp hu.1,
      RingHom.finitePresentation_algebraMap.mp hu.2⟩

/-- **Stacks 02G6, for G-unramified morphisms.** For a morphism of schemes `f : X ⟶ S`, the
following are equivalent:
1. `f` is G-unramified;
2. for all affine opens `U` of `X` and `V` of `S` with `U ⊆ f⁻¹(V)`, the ring map `Γ(S, V) → Γ(X,
U)` is G-unramified;
3. there are an open cover of `S` and open covers of the preimages of its members such that the
restrictions of `f` are G-unramified;
4. there are such covers by affine opens with G-unramified ring maps. -/
@[stacks 02G6 "G-unramified characterization"]
public theorem gUnramified_tfae {X S : Scheme.{u}} (f : X ⟶ S) :
    List.TFAE [
      GUnramified f,
      ∀ (U : X.Opens) (_ : IsAffineOpen U) (V : S.Opens) (_ : IsAffineOpen V)
        (hUV : U ≤ f ⁻¹ᵁ V),
        letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
        Algebra.GUnramified Γ(S, V) Γ(X, U),
      ∃ (J : Type u) (V : J → S.Opens),
        IsOpenCover V ∧
          ∀ j, ∃ (I : Type u) (U : I → X.Opens)
            (hU : (⨆ i, U i) = f ⁻¹ᵁ V j),
            ∀ i, GUnramified
              (f.resLE (V j) (U i) ((le_iSup U i).trans hU.le)),
      ∃ (J : Type u) (V : J → S.Opens),
        IsOpenCover V ∧
          (∀ j, IsAffineOpen (V j)) ∧
          ∀ j, ∃ (I : Type u) (U : I → X.Opens)
            (hU : (⨆ i, U i) = f ⁻¹ᵁ V j),
            (∀ i, IsAffineOpen (U i)) ∧
              ∀ i,
                let hUV : U i ≤ f ⁻¹ᵁ V j := (le_iSup U i).trans hU.le
                letI : Algebra Γ(S, V j) Γ(X, U i) := (f.appLE (V j) (U i) hUV).hom.toAlgebra
                Algebra.GUnramified Γ(S, V j) Γ(X, U i)] := by
  let Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop :=
    fun {A B} _ _ g => letI := g.toAlgebra; Algebra.GUnramified A B
  let P : MorphismProperty Scheme.{u} := fun _ _ f => GUnramified f
  have hP : P = affineLocally Q :=
    MorphismProperty.ext _ _ fun _ _ f => gUnramified_iff_affineLocally f
  have : HasRingHomProperty P Q := ⟨gUnramified_ringHom_propertyIsLocal, hP⟩
  have : P.Respects @IsOpenImmersion := HasRingHomProperty.respects_isOpenImmersion (P := P)
    gUnramified_ringHom_stableUnderCompositionWithLocalizationAwaySource
  exact HasRingHomProperty.tfae_appLE P Q f

end AlgebraicGeometry
