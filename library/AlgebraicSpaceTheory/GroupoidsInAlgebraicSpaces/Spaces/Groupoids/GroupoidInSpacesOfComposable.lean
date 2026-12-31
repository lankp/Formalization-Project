/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/GroupoidInSpacesOfComposable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.PointwiseComposition
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Sober.Defs

/-!
# The cartesian squares of the composition of a groupoid

The composition of a groupoid in algebraic spaces `(U, R, s, t, c)` over `B` is defined on
`R ×_{s, U, t} R`.  Together with either projection it gives a cartesian square
([Stacks, Tag 043Z]): two composable arrows are determined by their composite and one of them.

## Main definitions

* `AlgebraicGeometry.composableFst`, `AlgebraicGeometry.composableSnd`: the projections of the
  presheaf of composable arrows.

## Main results

* `AlgebraicGeometry.isIso_composableToPullback`: the presheaf of composable arrows is the fibre
  product of source and target.
* `AlgebraicGeometry.Space.isPullback_comp_snd`, `AlgebraicGeometry.Space.isPullback_fst_comp`:
  the squares of composition with the second and the first projection.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02X2, 043W, 043Z, 0450,
  0451, 04P9, 06K3
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace Deformation.PointwiseGroupoid

universe w u'

variable {U R : Type w} {source target : R → U}
  {comp : { p : R × R // source p.1 = target p.2 } → R}

/-- A composite determines its first factor, given the second. -/
private theorem eq_of_comp_eq (H : PointwiseGroupoid source target comp) {a a' b : R}
    (h : source a = target b) (h' : source a' = target b)
    (hc : comp ⟨(a, b), h⟩ = comp ⟨(a', b), h'⟩) : a = a' := by
  let _ := H.groupoid
  have ht : target a = target a' :=
    (H.target_comp a b h).symm.trans ((congrArg target hc).trans (H.target_comp a' b h'))
  let β : source b ⟶ target b := (H.arrowEquiv (source b) (target b)).symm ⟨b, rfl, rfl⟩
  let α : target b ⟶ target a := (H.arrowEquiv (target b) (target a)).symm ⟨a, h, rfl⟩
  let α' : target b ⟶ target a := (H.arrowEquiv (target b) (target a)).symm ⟨a', h', ht.symm⟩
  have hα : β ≫ α = β ≫ α' := (H.arrowEquiv (source b) (target a)).injective <| Subtype.ext <| by
    rw [H.comp_eq β α, H.comp_eq β α']
    simpa [α, α', β] using hc
  simpa [α, α'] using
    congrArg (fun f ↦ (H.arrowEquiv (target b) (target a) f).1) ((cancel_epi β).1 hα)

/-- Every arrow with the source of `b` is a composite with second factor `b`. -/
private theorem exists_comp_eq (H : PointwiseGroupoid source target comp) {b d : R}
    (h : source d = source b) : ∃ (a : R) (ha : source a = target b), comp ⟨(a, b), ha⟩ = d := by
  let _ := H.groupoid
  let β : source b ⟶ target b := (H.arrowEquiv (source b) (target b)).symm ⟨b, rfl, rfl⟩
  let γ : source b ⟶ target d := (H.arrowEquiv (source b) (target d)).symm ⟨d, h, rfl⟩
  let a := H.arrowEquiv (target b) (target d) (Groupoid.inv β ≫ γ)
  refine ⟨a.1, a.2.1, ?_⟩
  have hc := H.comp_eq β (Groupoid.inv β ≫ γ)
  rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp] at hc
  simpa [β, γ, a] using hc.symm

/-- Composition and the second projection from the pairs of composable arrows form a cartesian
square over two copies of the source map. -/
@[sga "3 V 1.2" "(2)"]
theorem isPullback_comp_snd (H : PointwiseGroupoid source target comp) :
    IsPullback (C := Type w) (TypeCat.ofHom comp)
      (TypeCat.ofHom fun p : { p : R × R // source p.1 = target p.2 } ↦ p.1.2)
      (TypeCat.ofHom source) (TypeCat.ofHom source) := by
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, ?_, fun d b h ↦ ?_⟩
  · ext p
    exact H.source_comp p.1.1 p.1.2 p.2
  · rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ ⟨hc, hb⟩
    obtain rfl : b = b' := hb
    exact Subtype.ext (Prod.ext (H.eq_of_comp_eq h h' hc) rfl)
  · obtain ⟨a, ha, hc⟩ := H.exists_comp_eq (b := b) (d := d) h
    exact ⟨⟨(a, b), ha⟩, hc, rfl⟩

end Deformation.PointwiseGroupoid

namespace AlgebraicGeometry

universe u

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}

section Composable

variable {U R : (BigFppfOver C S hS)ᵒᵖ ⥤ Type u} (s t : R ⟶ U)

/-- The first projection of the presheaf of composable pairs of arrows. -/
def composableFst : Deformation.composableArrows U R s t ⟶ R where
  app _ := ↾fun p ↦ p.1.1

/-- The second projection of the presheaf of composable pairs of arrows. -/
def composableSnd : Deformation.composableArrows U R s t ⟶ R where
  app _ := ↾fun p ↦ p.1.2

/-- The first projection of the presheaf of composable arrows, through the fibre product. -/
@[simp]
theorem composableToPullback_comp_pullbackFst :
    composableToPullback s t ≫ pullback.fst s t = composableFst s t :=
  pullback.lift_fst _ _ _

/-- The second projection of the presheaf of composable arrows, through the fibre product. -/
@[simp]
theorem composableToPullback_comp_pullbackSnd :
    composableToPullback s t ≫ pullback.snd s t = composableSnd s t :=
  pullback.lift_snd _ _ _

/-- The presheaf of composable arrows is the fibre product of the source and target maps. -/
theorem isPullback_composableFst_composableSnd :
    IsPullback (composableFst s t) (composableSnd s t) s t :=
  .of_forall_isPullback_app fun T ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨by ext p; exact p.2, fun _ _ h ↦ Subtype.ext (Prod.ext h.1 h.2),
      fun a b h ↦ ⟨⟨(a, b), h⟩, rfl, rfl⟩⟩

/-- The map from the presheaf of composable arrows to the chosen fibre product is an isomorphism. -/
instance isIso_composableToPullback : IsIso (composableToPullback s t) := by
  have h : composableToPullback s t =
      (isPullback_composableFst_composableSnd s t).isoPullback.hom :=
    pullback.hom_ext (by simp) (by simp)
  exact h ▸ inferInstance

end Composable

namespace Space

add_to_stacks 043Z "lower_left" AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct

/-- **Stacks 043Z.** For a groupoid in algebraic spaces, composition and the second projection from
the composable arrows form a cartesian square over two copies of the source map. -/
@[stacks 043Z "lower_right",
  stacks 04P9 "the lower-right square",
  stacks 0450 "the lower-left square for composition",
  stacks 0451 "the upper of the two lower left squares is cartesian"]
theorem isPullback_comp_snd {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B) :
    IsPullback G.comp
      (ObjectProperty.homMk (pullback.snd G.source.hom G.target.hom) :
        AlgebraicSpaces.fiberProduct C S hS G.source G.target ⟶ G.arrows)
      G.source G.source := by
  have h : IsPullback (composableToPullback G.source.hom G.target.hom ≫ G.comp.hom)
      (composableSnd G.source.hom G.target.hom) G.source.hom G.source.hom :=
    .of_forall_isPullback_app fun T ↦ (Classical.choice (G.pointwiseGroupoid T)).isPullback_comp_snd
  let e : Deformation.composableArrows G.objects.obj G.arrows.obj G.source.hom G.target.hom ≅
      pullback G.source.hom G.target.hom := asIso (composableToPullback G.source.hom G.target.hom)
  exact .of_map_of_faithful (ObjectProperty.ι _) (h.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Category.comp_id _)
    ((Category.comp_id _).trans (composableToPullback_comp_pullbackSnd _ _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- **Stacks 043Z.** For a groupoid in algebraic spaces, the first projection from the composable
arrows and composition form a cartesian square over two copies of the target map. -/
@[stacks 043Z "top_square",
  stacks 04P9 "the upper square"]
theorem isPullback_fst_comp {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B) :
    IsPullback
      (ObjectProperty.homMk (pullback.fst G.source.hom G.target.hom) :
        AlgebraicSpaces.fiberProduct C S hS G.source G.target ⟶ G.arrows)
      G.comp G.target G.target := by
  have h : IsPullback (composableFst G.source.hom G.target.hom)
      (composableToPullback G.source.hom G.target.hom ≫ G.comp.hom) G.target.hom G.target.hom :=
    .of_forall_isPullback_app fun T ↦ (Classical.choice (G.pointwiseGroupoid T)).isPullback_comp_fst
  let e : Deformation.composableArrows G.objects.obj G.arrows.obj G.source.hom G.target.hom ≅
      pullback G.source.hom G.target.hom := asIso (composableToPullback G.source.hom G.target.hom)
  exact .of_map_of_faithful (ObjectProperty.ι _) (h.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (composableToPullback_comp_pullbackFst _ _).symm)
    (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm))

end Space

end AlgebraicGeometry

end
