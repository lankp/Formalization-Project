/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Descent/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import SchemeTheory.LimitsOfSchemes.CoproductUniversal

/-!
# Property (B) of a morphism of schemes

A morphism `f : X ⟶ Y` has property (B) if étale coverings of `X ×_Y V`, for `V` étale over `Y`,
split into disjoint unions after an étale covering of `V`.

## Main definitions

* `DCAG.EtaleCohomology.HasPropertyB`: property (B).

## Main results

* `DCAG.EtaleCohomology.hasPropertyB_of_etaleNeighborhood_decomposition`: property (B) in étale
  neighbourhoods of points.

## References

* [Stacks Project, Tag 04DP](https://stacks.math.columbia.edu/tag/04DP)
* [Stacks Project, Tag 04DR](https://stacks.math.columbia.edu/tag/04DR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.EtaleCohomology

/-- The disjoint union of the schemes `W j` with `h j = i`. -/
noncomputable abbrev groupedPieces {I J : Type u} (h : J → I) (W : J → Scheme.{u}) (i : I) :=
  ∐ fun j : {j : J // h j = i} ↦ W j.1

/-- The disjoint union over `i` of the unions of the `W j` with `h j = i` is the union of all `W j`.
-/
noncomputable def groupedPiecesIso {I J : Type u} (h : J → I) (W : J → Scheme.{u}) :
    (∐ fun i : I ↦ groupedPieces h W i) ≅ ∐ W := by
  refine ⟨Sigma.desc (fun i ↦ Sigma.desc (fun j ↦ Sigma.ι W j.1)),
    Sigma.desc (fun j ↦ Sigma.ι (fun j' : {j' : J // h j' = h j} ↦ W j'.1)
      ⟨j, rfl⟩ ≫ Sigma.ι (fun i : I ↦ groupedPieces h W i) (h j)), ?_, ?_⟩
  · apply Sigma.hom_ext
    intro i
    apply Sigma.hom_ext
    intro j
    rcases j with ⟨j, rfl⟩
    simp [groupedPieces]
  · apply Sigma.hom_ext
    intro j
    simp [groupedPieces]

/-- The morphism from the union of the `W j` with `h j = i` to `B i` that morphisms `W j ⟶ B (h j)`
define. -/
noncomputable def groupedPiecesMap {I J : Type u} (h : J → I) (W : J → Scheme.{u})
    (B : I → Scheme.{u}) (a : ∀ j, W j ⟶ B (h j)) (i : I) : groupedPieces h W i ⟶ B i :=
  Sigma.desc fun j ↦ a j.1 ≫ eqToHom (congrArg B j.2)

/-- `groupedPiecesMap` respects morphisms to a scheme `Z`. -/
theorem groupedPiecesMap_subordinate {I J : Type u} (h : J → I)
    (W : J → Scheme.{u}) (B : I → Scheme.{u}) (T Z : Scheme.{u})
    (e : (∐ W) ≅ T) (a : ∀ j, W j ⟶ B (h j)) (t : ∀ i, B i ⟶ Z) (q : T ⟶ Z)
    (ha : ∀ j, a j ≫ t (h j) = Sigma.ι W j ≫ e.hom ≫ q)
    (i : I) (j : {j : J // h j = i}) :
    Sigma.ι (fun j' : {j' : J // h j' = i} ↦ W j'.1) j ≫ groupedPiecesMap h W B a i ≫ t i =
      Sigma.ι W j.1 ≫ e.hom ≫ q := by
  rcases j with ⟨j, rfl⟩
  simp [groupedPiecesMap, ha]

/-- Let `T` be the disjoint union of schemes `W j` with morphisms to members `B (h j)` of a family
over `Z`. Then `T` is also a disjoint union of schemes `A i` with morphisms `A i ⟶ B i` over `Z`. -/
theorem exists_subordinate_decomposition_of_refinement {I J : Type u} (h : J → I)
    (W : J → Scheme.{u}) (B : I → Scheme.{u}) (T Z : Scheme.{u})
    (e : (∐ W) ≅ T) (a : ∀ j, W j ⟶ B (h j)) (t : ∀ i, B i ⟶ Z) (q : T ⟶ Z)
    (ha : ∀ j, a j ≫ t (h j) = Sigma.ι W j ≫ e.hom ≫ q) :
    ∃ (A : I → Scheme.{u}) (e' : (∐ A) ≅ T) (b : ∀ i, A i ⟶ B i),
      ∀ i, b i ≫ t i = Sigma.ι A i ≫ e'.hom ≫ q := by
  refine ⟨fun i ↦ groupedPieces h W i, (groupedPiecesIso h W).trans e, groupedPiecesMap h W B a,
    fun i ↦ ?_⟩
  apply Sigma.hom_ext
  intro j
  rw [groupedPiecesMap_subordinate h W B T Z e a t q ha i j]
  simp [groupedPiecesIso]

/-- A scheme `T` over a disjoint union `∐ W` is the disjoint union of its base changes to the `W j`.
-/
theorem isIso_sigmaDesc_of_isPullback {J : Type u} {W P : J → Scheme.{u}} {T : Scheme.{u}}
    {g : T ⟶ ∐ W} {p : ∀ j, P j ⟶ T} {r : ∀ j, P j ⟶ W j}
    (h : ∀ j, IsPullback (p j) (r j) g (Sigma.ι W j)) : IsIso (Sigma.desc p) :=
  (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk T p)).mp
    (isUniversalColimit_sigmaCofan W (Cofan.mk T p) (Discrete.natTrans fun j ↦ r j.as) g
      (by ext; simp [(h _).w]) (.of_discrete _) fun j ↦ h j.as)

/-- The base change of a disjoint union of schemes is the disjoint union of the base changes. -/
noncomputable def baseChangeCoproductIso {J : Type u} {W : J → Scheme.{u}} {P T : Scheme.{u}}
    (e : (∐ W) ≅ P) (k : T ⟶ P) : (∐ fun j ↦ pullback k (Sigma.ι W j ≫ e.hom)) ≅ T :=
  have : IsIso (Sigma.desc fun j ↦ pullback.fst k (Sigma.ι W j ≫ e.hom)) :=
    isIso_sigmaDesc_of_isPullback (g := k ≫ e.inv)
      (r := fun j ↦ pullback.snd k (Sigma.ι W j ≫ e.hom)) fun j ↦
        (IsPullback.of_hasPullback k (Sigma.ι W j ≫ e.hom)).of_iso (.refl _) (.refl _) (.refl _)
          e.symm (by simp) (by simp) (by simp) (by simp)
  asIso (Sigma.desc fun j ↦ pullback.fst k (Sigma.ι W j ≫ e.hom))

/-- `baseChangeCoproductIso` on a component is the projection. -/
theorem baseChangeCoproductIso_ι {J : Type u} {W : J → Scheme.{u}} {P T : Scheme.{u}}
    (e : (∐ W) ≅ P) (k : T ⟶ P) (j : J) :
    Sigma.ι (fun j ↦ pullback k (Sigma.ι W j ≫ e.hom)) j ≫ (baseChangeCoproductIso e k).hom =
      pullback.fst k (Sigma.ι W j ≫ e.hom) :=
  Sigma.ι_comp_desc (fun j ↦ pullback.fst k (Sigma.ι W j ≫ e.hom)) j

/-- Étale coverings are jointly surjective. -/
instance etalePrecoverage_jointlySurjective : Scheme.JointlySurjective Scheme.etalePrecoverage :=
  Scheme.instJointlySurjectivePrecoverage

/-- An étale covering of an affine scheme has a refinement by finitely many affine schemes, with
open immersions to the members of the covering. -/
theorem exists_finite_affine_etale_refinement {X : Scheme.{u}} [IsAffine X]
    (𝒰 : X.Cover.{u} Scheme.etalePrecoverage) :
    ∃ (𝒲 : X.AffineCover.{u} @Etale) (_hfin : Finite 𝒲.I₀)
      (r : 𝒲.cover ⟶ 𝒰), ∀ j, IsOpenImmersion (r.h₀ j) := by
  let : MorphismProperty.RespectsLeft (@Etale) @IsOpenImmersion := ⟨fun i hi f hf ↦ by
    let : IsOpenImmersion i := hi
    let : Etale i := inferInstance
    let : Etale f := hf
    infer_instance⟩
  let : QuasiCompactCover 𝒰.toPreZeroHypercover := by
    apply AlgebraicGeometry.QuasiCompactCover.of_isOpenMap
    intro i
    have hEt : Etale (𝒰.f i) := 𝒰.map_prop i
    let : Flat (𝒰.f i) := (Etale.iff_flat_and_formallyUnramified.mp hEt).1
    let : LocallyOfFinitePresentation (𝒰.f i) :=
      (Etale.iff_flat_and_formallyUnramified.mp hEt).2.2
    exact Scheme.Hom.isOpenMap (𝒰.f i)
  obtain ⟨𝒲, r, hfin, hopen⟩ := AlgebraicGeometry.QuasiCompactCover.exists_hom 𝒰
  exact ⟨𝒲, hfin, r, hopen⟩

/-- Every point of a scheme has an affine étale neighbourhood. -/
theorem exists_affine_etale_neighborhood {V : Scheme.{u}} (v : V) :
    ∃ (N : EtaleNeighborhood V v), IsAffine N.scheme := by
  let 𝒜 := V.affineCover
  obtain ⟨x, hx⟩ := 𝒜.covers v
  let N : EtaleNeighborhood V v :=
    { scheme := 𝒜.X (𝒜.idx v)
      point := x
      toBase := 𝒜.f (𝒜.idx v)
      map_point := hx }
  refine ⟨N, ?_⟩
  dsimp [N]
  infer_instance

/-- A morphism `f : X ⟶ Y` has property (B) if, for every étale `V ⟶ Y` and every étale covering `U
i ⟶ X ×_Y V`, there is an étale covering `V j ⟶ V` such that each `X ×_Y V j` is a disjoint union of
schemes `W i` with morphisms `W i ⟶ U i` over `X ×_Y V`. -/
def HasPropertyB {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ {V : Scheme.{u}} (g : V ⟶ Y) [Etale g]
    (𝒰 : (pullback f g).Cover.{u} Scheme.etalePrecoverage),
    ∃ 𝒱 : V.Cover.{u} Scheme.etalePrecoverage, ∀ j,
      ∃ (q : pullback f (𝒱.f j ≫ g) ⟶ pullback f g),
        q ≫ pullback.fst f g = pullback.fst f (𝒱.f j ≫ g) ∧
        q ≫ pullback.snd f g = pullback.snd f (𝒱.f j ≫ g) ≫ 𝒱.f j ∧
      ∃ (W : 𝒰.I₀ → Scheme.{u}) (e : (∐ W) ≅ pullback f (𝒱.f j ≫ g))
          (a : ∀ i, W i ⟶ 𝒰.X i),
          ∀ i, a i ≫ 𝒰.f i = Sigma.ι W i ≫ e.hom ≫ q

/-- A morphism `f : X ⟶ Y` has property (B) if, for every étale `V ⟶ Y`, every étale covering `U i`
of `X ×_Y V` and every `v ∈ V`, there is an étale neighbourhood `N` of `v` such that `X ×_Y N` is a
disjoint union of schemes `W i` with morphisms `W i ⟶ U i` over `X ×_Y V`. -/
@[stacks 04DP]
theorem hasPropertyB_of_etaleNeighborhood_decomposition
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ {V : Scheme.{u}} (g : V ⟶ Y) [Etale g]
      (U : (pullback f g).Cover.{u} Scheme.etalePrecoverage) (v : V),
      ∃ (N : EtaleNeighborhood V v)
        (q : pullback f (N.toBase ≫ g) ⟶ pullback f g),
        q ≫ pullback.fst f g = pullback.fst f (N.toBase ≫ g) ∧
        q ≫ pullback.snd f g = pullback.snd f (N.toBase ≫ g) ≫ N.toBase ∧
        ∃ (W : U.I₀ → Scheme.{u}) (e : (∐ W) ≅ pullback f (N.toBase ≫ g))
          (a : ∀ i, W i ⟶ U.X i),
          ∀ i, a i ≫ U.f i = Sigma.ι W i ≫ e.hom ≫ q) :
    HasPropertyB f := by
  intro V g hg U
  choose N H using h g U
  exact ⟨Scheme.Cover.mkOfCovers V (fun v ↦ (N v).scheme) (fun v ↦ (N v).toBase)
    (fun v ↦ ⟨v, (N v).point, (N v).map_point⟩), H⟩

end DCAG.EtaleCohomology
