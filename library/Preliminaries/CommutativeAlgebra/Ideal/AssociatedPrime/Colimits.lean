/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/AssociatedPrime/Colimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.CommSq
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.ConnectedComponents
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Preliminaries.Categories.Filtered.SpanCocones

/-!
# Colimits over a preordered set: kernels, and the failure of exactness

Let `R` be a ring and let `I = {a, b, c}` be the partially ordered set with `a < b` and `a < c`
and no other strict inequalities. A system of `R`-modules over `I` is a triple `M_a, M_b, M_c`
of `R`-modules together with two `R`-module maps `μ_ab : M_a → M_b` and `μ_ac : M_a → M_c`, that
is, a span in the category of `R`-modules, and its colimit is the pushout

`M = colim_{i ∈ I} M_i = Coker(μ_ab ⊕ -μ_ac : M_a → M_b ⊕ M_c)`

with canonical maps `inl : M_b → M`, `inr : M_c → M` and `μ_ab ≫ inl = μ_ac ≫ inr : M_a → M`.
The kernels of the canonical maps out of the system can be read off from this description: the
kernel of `M_a → M` is `Ker(μ_ab) + Ker(μ_ac)` and the kernel of `M_b → M` is the image of
`Ker(μ_ac)` under `μ_ab`. So a class `μ_i(x_i)` can vanish in the colimit without `x_i` dying in
the system, and Lemma 00D7 fails over a preordered set that is not directed.

Exactness fails over `I` as well. The system `(0, B, C, 0, 0)` maps to `(A, B, C, μ_ab, μ_ac)` by
the morphism of systems `(0 → A, 𝟙 B, 𝟙 C)`, which is injective on each object, and its colimit
is the coproduct `L = B ⊔ C`; the induced map of colimits `ψ : L → M` kills `l (μ_ab x) - r (μ_ac
x)`, which is a nonzero element of the coproduct as soon as the span is nonzero. So the conclusion
of Lemma 00DB fails for systems over `I`.

Directedness is what is missing, and it is enough to have it componentwise: if every span in an
index category `J` is completed by a commutative square and every pair of parallel morphisms in
`J` is coequalized — the assumptions of Lemma 002X, which make `J` *pseudofiltered* — then `J` is
the disjoint union of its connected components, each filtered, so the colimit over `J` is the
coproduct of the colimits over the components. The first is exact by AB5, the second by AB4, and
AB4 follows from AB5, so colimits over `J` are exact.

## Main results

* `CategoryTheory.hasExactColimitsOfShape_of_isPseudofiltered`: in an abelian category with exact
  filtered colimits, colimits over a pseudofiltered index category are exact.

## References

* [Stacks Project, Tag 00D8](https://stacks.math.columbia.edu/tag/00D8)
* [Stacks Project, Tag 00DC](https://stacks.math.columbia.edu/tag/00DC)
* [Stacks Project, Tag 04B0](https://stacks.math.columbia.edu/tag/04B0)
-/

@[expose] public section

universe w v u u₁ v₁

open CategoryTheory Limits

section Pseudofiltered

/-- A connected category in which every span can be completed to a commutative square and every
pair of parallel morphisms can be coequalized is filtered. -/
private lemma isFiltered_of_isPreconnected {K : Type u₁} [Category.{v₁} K] [IsPreconnected K]
    [Nonempty K]
    (hspan : ∀ ⦃x y z : K⦄ (a : x ⟶ y) (b : x ⟶ z), ∃ (t : K) (c : y ⟶ t) (d : z ⟶ t),
      a ≫ c = b ≫ d)
    (hpar : ∀ ⦃x y : K⦄ (a b : x ⟶ y), ∃ (z : K) (c : y ⟶ z), a ≫ c = b ≫ c) : IsFiltered K where
  cocone_objs x y := exists_cocone_of_zigzag hspan (isPreconnected_zigzag x y)
  cocone_maps := hpar

/-- The objects of a connected component are closed under zigzags. -/
private lemma objectProperty_of_zigzag {K : Type u₁} [Category.{v₁} K]
    {j : ConnectedComponents K} {x t : K} (hx : j.objectProperty x) (h : Zigzag x t) :
    j.objectProperty t :=
  (Quotient.sound' h.symm).trans hx

/-- Each connected component of a category in which every span can be completed to a commutative
square and every pair of parallel morphisms can be coequalized is filtered. -/
private lemma isFiltered_component {K : Type u₁} [Category.{v₁} K]
    (hspan : ∀ ⦃x y z : K⦄ (a : x ⟶ y) (b : x ⟶ z), ∃ (t : K) (c : y ⟶ t) (d : z ⟶ t),
      a ≫ c = b ≫ d)
    (hpar : ∀ ⦃x y : K⦄ (a b : x ⟶ y), ∃ (z : K) (c : y ⟶ z), a ≫ c = b ≫ c)
    (j : ConnectedComponents K) : IsFiltered j.Component := by
  refine isFiltered_of_isPreconnected (fun x y z a b ↦ ?_) (fun x y a b ↦ ?_)
  · obtain ⟨t, c, d, hcd⟩ := hspan a.hom b.hom
    exact ⟨⟨t, objectProperty_of_zigzag y.property (.of_hom c)⟩, ObjectProperty.homMk c,
      ObjectProperty.homMk d, ObjectProperty.hom_ext _ (by simpa using hcd)⟩
  · obtain ⟨t, c, hc⟩ := hpar a.hom b.hom
    exact ⟨⟨t, objectProperty_of_zigzag y.property (.of_hom c)⟩, ObjectProperty.homMk c,
      ObjectProperty.hom_ext _ (by simpa using hc)⟩

variable {C : Type u} [Category.{v} C]

/-- If `colim : (K ⥤ C) ⥤ C` preserves monomorphisms, then `colimMap φ` is a monomorphism as soon
as every component of `φ` is. -/
private lemma mono_colimMap {K : Type u₁} [Category.{v₁} K] [HasColimitsOfShape K C]
    [(colim (J := K) (C := C)).PreservesMonomorphisms] {X₁ X₂ : K ⥤ C} (φ : X₁ ⟶ X₂)
    (hφ : ∀ k, Mono (φ.app k)) : Mono (colimMap φ) :=
  MorphismProperty.colimMap (W := MorphismProperty.monomorphisms C) φ hφ

section Sigma

variable {I : Type w} {D : I → Type w} [∀ i, Category.{w} (D i)] {X₁ X₂ : (Σ i, D i) ⥤ C}

variable (X : (Σ i, D i) ⥤ C) [HasColimit X] [∀ i, HasColimit (Sigma.incl i ⋙ X)]
  [HasCoproduct fun i ↦ colimit (Sigma.incl i ⋙ X)]

/-- A colimit over a disjoint union of categories is the coproduct of the colimits over the
summands: the comparison maps `colimit.pre X (Sigma.incl i)` assemble into an isomorphism
`∐ i, colimit (Sigma.incl i ⋙ X) ≅ colimit X`. -/
@[simps hom]
private noncomputable def sigmaColimitIso :
    (∐ fun i ↦ colimit (Sigma.incl i ⋙ X)) ≅ colimit X where
  hom := Limits.Sigma.desc fun i ↦ colimit.pre X (Sigma.incl i)
  inv := colimit.desc X (Cocone.mk _
    { app := fun p ↦ colimit.ι (Sigma.incl p.1 ⋙ X) p.2 ≫
        Sigma.ι (fun i ↦ colimit (Sigma.incl i ⋙ X)) p.1
      naturality := by
        rintro ⟨i, x⟩ ⟨-, y⟩ ⟨f⟩
        simpa using colimit.w_assoc (Sigma.incl i ⋙ X) f
          (Sigma.ι (fun i ↦ colimit (Sigma.incl i ⋙ X)) i) })
  hom_inv_id := by
    ext i x
    simp only [Sigma.ι_comp_desc_assoc, colimit.ι_pre_assoc, colimit.ι_desc, Category.comp_id]
    rfl
  inv_hom_id := by
    ext ⟨i, x⟩
    simp only [colimit.ι_desc_assoc, Category.comp_id]
    exact (Category.assoc ..).trans <| (whisker_eq (colimit.ι (Sigma.incl i ⋙ X) x)
      (Sigma.ι_comp_desc _ i)).trans (colimit.ι_pre X (Sigma.incl i) x)

variable [∀ i, HasColimit (Sigma.incl i ⋙ X₁)] [∀ i, HasColimit (Sigma.incl i ⋙ X₂)]
  [HasCoproduct fun i ↦ colimit (Sigma.incl i ⋙ X₁)]
  [HasCoproduct fun i ↦ colimit (Sigma.incl i ⋙ X₂)] [HasColimit X₁] [HasColimit X₂]

/-- `sigmaColimitIso` is natural: under it, `colimMap φ` becomes the coproduct of the maps induced
on the colimits over the summands. -/
private lemma sigmaMap_comp_sigmaColimitIso_hom (φ : X₁ ⟶ X₂) :
    (Limits.Sigma.map fun i ↦ colimMap (Functor.whiskerLeft (Sigma.incl i) φ)) ≫
      (sigmaColimitIso X₂).hom = (sigmaColimitIso X₁).hom ≫ colimMap φ := by
  ext i x
  simp only [sigmaColimitIso_hom, Sigma.ι_map_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,
    ι_colimMap_assoc, colimit.ι_pre, colimit.ι_pre_assoc, ι_colimMap, Functor.whiskerLeft_app]

/-- Taking the colimit over a disjoint union of categories preserves monomorphisms as soon as
taking it over each summand and over the discrete category of the index set does. -/
private lemma preservesMonomorphisms_colim_sigma [HasPullbacks C] [HasColimitsOfSize.{w, w} C]
    [∀ i, (colim (J := D i) (C := C)).PreservesMonomorphisms]
    [(colim (J := Discrete I) (C := C)).PreservesMonomorphisms] :
    (colim (J := Σ i, D i) (C := C)).PreservesMonomorphisms where
  preserves {X₁ X₂} φ hφ := by
    have happ := (NatTrans.mono_iff_mono_app φ).1 hφ
    have : Mono (Limits.Sigma.map fun i ↦ colimMap (Functor.whiskerLeft (Sigma.incl i) φ)) :=
      mono_colimMap (K := Discrete I) _ fun k ↦ mono_colimMap _ fun _ ↦ happ _
    have key : colimMap φ = (sigmaColimitIso X₁).inv ≫
        (Limits.Sigma.map fun i ↦ colimMap (Functor.whiskerLeft (Sigma.incl i) φ)) ≫
          (sigmaColimitIso X₂).hom := by
      rw [sigmaMap_comp_sigmaColimitIso_hom φ, Iso.inv_hom_id_assoc]
    rw [colim_map, key]
    infer_instance

/-- Colimits over a disjoint union of filtered categories are exact in an abelian category with
exact filtered colimits. -/
private lemma hasExactColimitsOfShape_sigma [Abelian C] [HasColimitsOfSize.{w, w} C]
    [AB5OfSize.{w, w} C] [∀ i, IsFiltered (D i)] : HasExactColimitsOfShape (Σ i, D i) C := by
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  have : AB4OfSize.{w} C := AB4.of_AB5 C
  have : (colim (J := Σ i, D i) (C := C)).PreservesMonomorphisms :=
    preservesMonomorphisms_colim_sigma
  exact hasExactColimitsOfShape_of_preservesMono C _

end Sigma

end Pseudofiltered

/-- Let `J` be an index category satisfying the assumptions of Stacks 002X: every span
`y ← x → z` is completed by some commutative square, and every pair of parallel morphisms
`a b : x ⟶ y` is coequalized by some `c : y ⟶ z`. Then taking colimits of diagrams over `J` in an
abelian category with exact filtered colimits is exact. -/
@[stacks 04B0 "Stated as `HasExactColimitsOfShape J C`, i.e. `colim : (J ⥤ C) ⥤ C` preserves
finite limits, which for a left adjoint is exactness and is the form of `Stacks 00DB` the source
asks for. The assumptions of `Stacks 002X` are spelled out because Mathlib has no predicate for
a pseudofiltered category. Stated for an arbitrary abelian category with colimits of size `w`
whose filtered colimits are exact, instead of the source's abelian groups, since the source's
proof uses only that; AB4 is derived from AB5 rather than assumed."]
theorem CategoryTheory.hasExactColimitsOfShape_of_isPseudofiltered {C : Type u}
    [Category.{v} C] [Abelian C] [Limits.HasColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
    {J : Type w} [Category.{w} J]
    (hspan : ∀ ⦃x y z : J⦄ (a : x ⟶ y) (b : x ⟶ z), ∃ (t : J) (c : y ⟶ t) (d : z ⟶ t),
      a ≫ c = b ≫ d)
    (hpar : ∀ ⦃x y : J⦄ (a b : x ⟶ y), ∃ (z : J) (c : y ⟶ z), a ≫ c = b ≫ c) :
    HasExactColimitsOfShape J C := by
  have : ∀ j : ConnectedComponents J, IsFiltered j.Component :=
    isFiltered_component hspan hpar
  have : HasExactColimitsOfShape (Decomposed J) C := hasExactColimitsOfShape_sigma
  exact HasExactColimitsOfShape.of_domain_equivalence C decomposedEquiv

end
