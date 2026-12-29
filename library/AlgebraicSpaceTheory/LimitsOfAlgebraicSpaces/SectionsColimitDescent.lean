/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/SectionsColimitDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import SchemeTheory.LimitsOfSchemes.AffineLimitGlobalSections
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Global sections of a quasi-coherent module on a limit of algebraic spaces

Let `X = lim Xᵢ` be the limit in a limit situation over `S` (Situation 084R,
`AlgebraicGeometry.Space.LimitSituation`): a directed inverse system of quasi-compact and
quasi-separated algebraic spaces over `S` with affine transition morphisms, its limit `X`, and a
chosen index `0`. For a module `ℱ₀` on `X₀` set `ℱᵢ = f_{0i}^*ℱ₀` for `i ≥ 0` and
`ℱ = f_0^*ℱ₀`. Stacks 07SI asserts that `Γ(X, ℱ) = colim_{i ≥ 0} Γ(Xᵢ, ℱᵢ)` when `ℱ₀` is
quasi-coherent.

This file states that assertion, shows that a system of equalizers has the equalizer of the
colimits as its colimit, and proves the structure-sheaf case of Stacks 01Z0, so that the
assertion follows from equalizer presentations of the groups of global sections.

## Main definitions

* `DCAG.IsStagesColimit` is the elementwise form of "`T` is the filtered colimit of the stages
  `G i` along `ι`": the maps to `T` are compatible with the transition maps, every element of `T`
  comes from a stage, and two elements of a stage with the same image in `T` already agree at
  some later stage. For a directed index set these three conditions are exactly the assertion
  that `T = colim G i`.
* `AlgebraicGeometry.Space.modulePullbackSections` is the inverse image of a global section of an
  `𝒪`-module along a morphism of algebraic spaces: a global section is a morphism out of the
  structure sheaf (`SheafOfModules.unitHomEquiv`), and its inverse image is the inverse image of
  that morphism read through `AlgebraicGeometry.Space.modulePullbackUnitIso`.
* `AlgebraicGeometry.Space.LimitSituation.stage`,
  `AlgebraicGeometry.Space.LimitSituation.limitSpace`,
  `AlgebraicGeometry.Space.LimitSituation.transition` and
  `AlgebraicGeometry.Space.LimitSituation.projection` read a limit situation in the category of
  algebraic spaces over the base.

## Main results

* `DCAG.IsStagesColimit.ofEquiv`: a colimit assertion transports along stagewise bijections
  compatible with the transition maps and the maps to the vertex.
* `AlgebraicGeometry.isStagesColimit_appTop_of_isAffine_of_isLimit_of_directed`: for an inverse
  system of *affine* schemes over a directed preorder, the ring of global sections of the limit
  is the filtered colimit of the rings of global sections of the stages, in the elementwise form
  `DCAG.IsStagesColimit`.

## Implementation notes

The colimit assertion is stated by its three elementwise clauses rather than as
`CategoryTheory.Limits.IsColimit` of a cocone of abelian groups: the maps
`Γ(Xᵢ, ℱᵢ) → Γ(Xⱼ, ℱⱼ)` are built from the inverse-image comparison
`AlgebraicGeometry.Space.modulePullbackCompIso`, which composes only up to a canonical
isomorphism, so the stages do not form a strict diagram without extra coherence. For a directed
index set the three clauses are exactly the assertion `Γ(X, ℱ) = colim Γ(Xᵢ, ℱᵢ)`.
`DCAG.IsStagesColimit.equalizer` and `DCAG.IsStagesColimit.ofEquiv` hold over any preorder.

The index set of `AlgebraicGeometry.Space.LimitSituation` lies in the universe of the site. Over
an index set one universe up the scheme-level assertion of Stacks 01Z0 is false
(`DCAG.LimitSectionsIdentification.not_card_01Z0`).

`AlgebraicGeometry.Space.LimitSituation` records `X` only as a limiting cone of presheaves; that
the limit is an algebraic space is Stacks 07SF and needs the size hypotheses of that tag, so it
appears below as an explicit hypothesis `hX`.

## References

* [Stacks Project, Tag 07SI](https://stacks.math.columbia.edu/tag/07SI)
* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 07SG](https://stacks.math.columbia.edu/tag/07SG)
* [Stacks Project, Tag 01Z0](https://stacks.math.columbia.edu/tag/01Z0)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w₁ w₂ w₃ w₄ v u

namespace DCAG

/-! ### Filtered colimits of a system of stages, elementwise -/

/-- **The elementwise form of "`T` is the filtered colimit of the stages `G i`".** The index is
any preorder; `trans` are the transition maps of the system and `ι` the maps to `T`.

For a directed index set the three clauses are exactly the assertion that `T` is the colimit of
the system: the maps to `T` form a cocone, the cocone is jointly surjective, and two elements of
one stage with the same image in `T` become equal at some later stage. -/
structure IsStagesColimit {I : Type v} [Preorder I] {G : I → Type w₁} {T : Type w₂}
    (trans : ∀ i j : I, i ≤ j → G i → G j) (ι : ∀ i : I, G i → T) : Prop where
  /-- The maps to `T` are compatible with the transition maps. -/
  ι_trans : ∀ (i j : I) (h : i ≤ j) (s : G i), ι j (trans i j h s) = ι i s
  /-- Every element of `T` comes from some stage. -/
  exists_stage : ∀ t : T, ∃ (i : I) (s : G i), ι i s = t
  /-- Two elements of one stage with the same image in `T` agree at some later stage. -/
  exists_trans_eq : ∀ (i : I) (s s' : G i), ι i s = ι i s' →
    ∃ (j : I) (h : i ≤ j), trans i j h s = trans i j h s'

/-! ### The ring-theoretic reading of a colimit assertion -/

section Ring

variable {ι : Type v} [Preorder ι] {G : ι → Type w₁} [∀ i, CommRing (G i)]
  {A : Type w₂} [CommRing A] {f : ∀ i j, i ≤ j → G i →+* G j} {φ : ∀ i, G i →+* A}

/-- For a colimit assertion of rings, the maps to the vertex are compatible with the transition
maps. -/
theorem IsStagesColimit.hφ
    (h : IsStagesColimit (fun i j hij x => f i j hij x) (fun i x => φ i x))
    (i j : ι) (hij : i ≤ j) (x : G i) : φ j (f i j hij x) = φ i x :=
  h.ι_trans i j hij x

/-- For a colimit assertion of rings, every element of the vertex comes from a stage. -/
theorem IsStagesColimit.hsurj
    (h : IsStagesColimit (fun i j hij x => f i j hij x) (fun i x => φ i x))
    (a : A) : ∃ (i : ι) (x : G i), φ i x = a :=
  h.exists_stage a

/-- For a colimit assertion of rings, an element of a stage that dies in the colimit already
dies at a later stage. -/
theorem IsStagesColimit.hzero
    (h : IsStagesColimit (fun i j hij x => f i j hij x) (fun i x => φ i x))
    (i : ι) (x : G i) (hx : φ i x = 0) : ∃ (j : ι) (hij : i ≤ j), f i j hij x = 0 := by
  obtain ⟨j, hij, hj⟩ := h.exists_trans_eq i x 0 (by rw [hx, map_zero])
  exact ⟨j, hij, by simpa only [map_zero] using hj⟩

/-- **A colimit assertion for a system of rings, in ring-theoretic form.** For ring
homomorphisms `f` and `φ`, `DCAG.IsStagesColimit` holds exactly when the maps `φ` are
compatible with the `f`, every element of `A` comes from a stage, and an element of a stage
whose image in `A` vanishes already vanishes at a later stage. -/
theorem isStagesColimit_iff_ring :
    IsStagesColimit (fun i j hij x => f i j hij x) (fun i x => φ i x) ↔
      ((∀ (i j : ι) (hij : i ≤ j) (x : G i), φ j (f i j hij x) = φ i x) ∧
        (∀ a : A, ∃ (i : ι) (x : G i), φ i x = a) ∧
        ∀ (i : ι) (x : G i), φ i x = 0 → ∃ (j : ι) (hij : i ≤ j), f i j hij x = 0) := by
  refine ⟨fun h => ⟨h.hφ, h.hsurj, h.hzero⟩, fun ⟨hφ, hsurj, hzero⟩ => ⟨hφ, hsurj, ?_⟩⟩
  intro i x y hxy
  obtain ⟨j, hij, hj⟩ := hzero i (x - y) (by rw [map_sub, hxy, sub_self])
  exact ⟨j, hij, sub_eq_zero.mp ((map_sub _ x y).symm.trans hj)⟩

end Ring

/-- **A colimit assertion transports along stagewise bijections.** If each stage `G' i` is in
bijection with `G i` and the vertex `T'` with `T`, compatibly with the transition maps and the
maps to the vertex, then `T'` is the filtered colimit of the `G' i` as soon as `T` is the
filtered colimit of the `G i`. -/
theorem IsStagesColimit.ofEquiv {I : Type v} [Preorder I]
    {G : I → Type w₁} {T : Type w₂} {G' : I → Type w₃} {T' : Type w₄}
    {trans : ∀ i j : I, i ≤ j → G i → G j} {ι : ∀ i : I, G i → T}
    (trans' : ∀ i j : I, i ≤ j → G' i → G' j) (ι' : ∀ i : I, G' i → T')
    (e : ∀ i : I, G' i ≃ G i) (eT : T' ≃ T)
    (he : ∀ (i j : I) (h : i ≤ j) (s : G' i), e j (trans' i j h s) = trans i j h (e i s))
    (heT : ∀ (i : I) (s : G' i), eT (ι' i s) = ι i (e i s))
    (hG : IsStagesColimit trans ι) : IsStagesColimit trans' ι' where
  ι_trans i j h s := eT.injective (by simp only [heT, he, hG.ι_trans])
  exists_stage t := by
    obtain ⟨i, s, hs⟩ := hG.exists_stage (eT t)
    exact ⟨i, (e i).symm s,
      eT.injective (by simpa only [heT, Equiv.apply_symm_apply] using hs)⟩
  exists_trans_eq i s s' hss := by
    obtain ⟨j, hij, hj⟩ := hG.exists_trans_eq i (e i s) (e i s')
      (by simp only [← heT]; exact congrArg eT hss)
    exact ⟨j, hij, (e j).injective (by simpa only [he] using hj)⟩

end DCAG

namespace AlgebraicGeometry

/-! ### The affine case of Stacks 01Z0 for the structure sheaf, elementwise -/

section AffineStructureSheaf

variable {α : Type u} [Preorder α] [IsDirected α (· ≤ ·)] [Nonempty α]
  (E : αᵒᵖ ⥤ Scheme.{u}) (c : Cone E) (hc : IsLimit c) [∀ a, IsAffine (E.obj a)]

include hc in
/-- **The ring of global sections of a limit of affine schemes is the filtered colimit of the
rings of global sections of the stages**, in the elementwise form `DCAG.IsStagesColimit`: the
transition maps are the pullbacks of global sections along the morphisms of the inverse system
and the maps to the vertex are the pullbacks along the projections of the limiting cone. -/
@[stacks 01Z0 "for the structure sheaf over a directed inverse system of affine schemes, with \
the index set in the universe of the schemes",
  ega "IV 8.5.4" "special case",
  sga "3 VIB 10.0" "(i), special case"]
theorem isStagesColimit_appTop_of_isAffine_of_isLimit_of_directed :
    DCAG.IsStagesColimit (G := fun a : α => (Γ(E.obj (op a), ⊤) : Type u))
      (T := (Γ(c.pt, ⊤) : Type u))
      (fun (a b : α) (h : a ≤ b) x => (E.map (homOfLE h).op).appTop.hom x)
      (fun (a : α) x => (c.π.app (op a)).appTop.hom x) :=
  DCAG.isStagesColimit_iff_ring.2
    ⟨fun a b h x => by rw [← elementwise_of% Scheme.Hom.comp_appTop, c.w (homOfLE h).op],
      exists_appTop_eq_of_isAffine_of_isLimit_of_directed E c hc,
      exists_ge_appTop_map_eq_zero_of_isAffine_of_isLimit_of_directed E c hc⟩

end AffineStructureSheaf

end AlgebraicGeometry

namespace AlgebraicGeometry.Space

/-! ### Inverse image of a global section of a module -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Situation 084R in the category of algebraic spaces -/

namespace LimitSituation

variable {B S hS} {hZ : B.Contains (⊤_ Scheme.{u})}
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (A : LimitSituation B S hS hZ X)

/-- The stages of a limit situation at or beyond its chosen index, as a preorder. -/
abbrev Stages := {i : A.I // A.base ≤ i}

/-- The stages of a limit situation at or beyond its chosen index are nonempty. -/
instance : Nonempty A.Stages := ⟨⟨A.base, le_refl _⟩⟩

/-- The stages of a limit situation at or beyond its chosen index are directed. -/
instance : IsDirected A.Stages (· ≤ ·) where
  directed i j := by
    obtain ⟨k, hik, hjk⟩ := A.isDirected.directed i.1 j.1
    exact ⟨⟨k, i.2.trans hik⟩, hik, hjk⟩

/-- The stage `Xᵢ` of a limit situation, as an object of the category of algebraic spaces over
the base. -/
def stage (i : A.I) : AlgebraicSpaces B S hS := ⟨A.system.obj (op i), A.isAlgebraicSpace i⟩

end LimitSituation

end AlgebraicGeometry.Space

end
