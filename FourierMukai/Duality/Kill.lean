/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.CategoryTheory.Triangulated.LocallySmallRoof

/-!
# Killing a map into the kernel of a finite localization

A categorical step of GL26 §2.4 (`sec:duality`) over algebraic spaces: the core of Stacks 0A9C
("killing a map to a complex with support"), used for the open locality of `p^×`
(`FourierMukai/Duality/UnboundedRestriction.lean`, [Nee23, Lemma 5.20]; Stacks 0A9P).

Let `L ⊣ G` be an adjunction of triangulated categories with `L` exact and `G` fully faithful
(the counit invertible), and let the kernel of `L` be detected by a family of compact objects
`K i` killed by `L` (an object right orthogonal to all shifts of the `K i` is in the image of `G`).
Then (`exists_kill`) every morphism `α : c₁ ⟶ E` from a compact object to an object killed by `L`
is killed by some `s : c ⟶ c₁` with `c` compact and `L s` invertible.

The proof: let `i : F ⟶ c₁` be the fibre of `α`.  As `L E = 0`, `L i` is invertible, and AxiomMath's
`CategoryTheory.Pretriangulated.exists_roof` (Stacks 08EH in Neeman's form) for `(L i)⁻¹` gives a
compact `c` and `s₀ : c ⟶ c₁`, `g : c ⟶ F` with `L s₀` invertible and `L g = L s₀ ≫ (L i)⁻¹`.  Then
`s = g ≫ i` satisfies `L s = L s₀` and `s ≫ α = 0`.

`exists_kill_of_locallySmall` is the same statement for categories whose morphisms are only
`w`-small (such as the standard model of `D_qc` of an algebraic space), with AxiomMath's
`exists_roof_of_locallySmall` in place of `exists_roof`.

## Main results

* `exists_kill`: A morphism from a compact object into the kernel of `L` is killed by a compact
  `s : c ⟶ c₁` invertible after `L`.
* `exists_kill_of_locallySmall`: `exists_kill` for categories with `w`-small morphisms and
  `Type w`-indexed direct sums.

## References

* [Nee23] Lemma 5.20.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08EH, 0A9C, 0A9P.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ObjectProperty

namespace FourierMukai.Duality

universe w v v' u u'

section Kill

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]
  [HasCoproducts.{v} T]
  {T' : Type u'} [Category.{v} T'] [Preadditive T'] [HasZeroObject T'] [HasShift T' ℤ]
  [∀ n : ℤ, (shiftFunctor T' n).Additive] [Pretriangulated T']
  {L : T ⥤ T'} {G : T' ⥤ T} (adj : L ⊣ G) [L.CommShift ℤ] [L.IsTriangulated]
  {ι : Type v} (K : ι → T)

/-- **A morphism from a compact object into the kernel of `L` is killed by a compact
`s : c ⟶ c₁` invertible after `L`** (Neeman's factorization lemma; the core of Stacks 0A9C). -/
theorem exists_kill [IsIso adj.counit] (hK : ∀ i, IsCompactObject.{v} (K i))
    (hLK : ∀ i, IsZero (L.obj (K i)))
    (hloc : ∀ E : T, (∀ i (n : ℤ) (g : (K i)⟦n⟧ ⟶ E), g = 0) → IsIso (adj.unit.app E))
    {c₁ E : T} [IsCompactObject.{v} c₁] (α : c₁ ⟶ E) (hE : IsZero (L.obj E)) :
    ∃ (c : T) (s : c ⟶ c₁), IsCompactObject.{v} c ∧ IsIso (L.map s) ∧ s ≫ α = 0 := by
  obtain ⟨F, i, _, hT⟩ := distinguished_cocone_triangle₁ α
  have : IsIso (L.map i) := (Triangle.isZero₃_iff_isIso₁ _ (L.map_distinguished _ hT)).1 hE
  obtain ⟨c, s, g, hc, hs, hg⟩ := exists_roof adj K hK hLK hloc (inv (L.map i))
  refine ⟨c, g ≫ i, hc, ?_, ?_⟩
  · rwa [L.map_comp, hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · have h : i ≫ α = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [Category.assoc, h, comp_zero]

end Kill

section LocallySmall

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]
  [LocallySmall.{w} T] [HasCoproducts.{w} T]
  {T' : Type u'} [Category.{v'} T'] [Preadditive T'] [HasZeroObject T'] [HasShift T' ℤ]
  [∀ n : ℤ, (shiftFunctor T' n).Additive] [Pretriangulated T'] [IsTriangulated T']
  [LocallySmall.{w} T'] [HasCoproducts.{w} T']

/-- **`exists_kill` for categories with `w`-small morphisms and `Type w`-indexed direct sums**, from
AxiomMath's `exists_roof_of_locallySmall`. -/
theorem exists_kill_of_locallySmall
    {L : T ⥤ T'} {G : T' ⥤ T} (adj : L ⊣ G) [L.CommShift ℤ] [L.IsTriangulated]
    [IsIso adj.counit] {ι : Type w} (K : ι → T)
    (hK : ∀ i, IsCompactObject.{w} (K i)) (hLK : ∀ i, IsZero (L.obj (K i)))
    (hloc : ∀ E : T, (∀ i (n : ℤ) (g : (K i)⟦n⟧ ⟶ E), g = 0) → IsIso (adj.unit.app E))
    {c₁ E : T} (hc₁ : IsCompactObject.{w} c₁) (α : c₁ ⟶ E) (hE : IsZero (L.obj E)) :
    ∃ (c : T) (s : c ⟶ c₁), IsCompactObject.{w} c ∧ IsIso (L.map s) ∧ s ≫ α = 0 := by
  obtain ⟨F, i, _, hT⟩ := distinguished_cocone_triangle₁ α
  have : IsIso (L.map i) := (Triangle.isZero₃_iff_isIso₁ _ (L.map_distinguished _ hT)).1 hE
  obtain ⟨c, s, g, hc, hs, hg⟩ := exists_roof_of_locallySmall adj K hK hLK hloc hc₁ (inv (L.map i))
  refine ⟨c, g ≫ i, hc, ?_, ?_⟩
  · rwa [L.map_comp, hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · have h : i ≫ α = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [Category.assoc, h, comp_zero]

end LocallySmall

end FourierMukai.Duality

#print axioms FourierMukai.Duality.exists_kill
#print axioms FourierMukai.Duality.exists_kill_of_locallySmall
