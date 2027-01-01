/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/QuasiCompact/CoveringSetOfObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import Preliminaries.SitesAndSheaves.QuasiCompact.SheafifiedYoneda

/-!
# Finite coproducts of representable sheaves that cover the final sheaf

For an object `U` of a site let `h_U^#` be the sheaf associated to the presheaf that `U` represents.
Let `B` be a set of objects such that

* the final sheaf `*` is covered by finitely many `h_U^#` with `U` in `B`;
* every covering of an object of `B` has a refinement by a finite covering with members in `B`;
* for `U` and `U'` in `B` the sheaf `h_U^# ⨯ h_{U'}^#` is covered by finitely many `h_V^#` with `V`
  in `B`, each mapping to it by a pair of morphisms `V ⟶ U` and `V ⟶ U'`.

Let `S` be the set of the finite coproducts of the sheaves `h_U^#` with `U` in `B`. Then every `G`
with `G ⟶ *` surjective receives a morphism from some `K` in `S` with `K ⟶ *` surjective, and
`K ⨯ K` is quasi-compact for every `K` in `S` ([Stacks, Tag 0GMS], case (2)).

## Main definitions

* `CategoryTheory.Sheaf.coveringSetOfObjects`: the set `S`.

## Main results

* `CategoryTheory.Sheaf.exists_mem_coveringSetOfObjects`: the first statement.
* `CategoryTheory.Sheaf.isQuasiCompact_prod_self_of_mem_coveringSetOfObjects`: the second statement.
* `CategoryTheory.Sheaf.exists_set_isLocallySurjective_and_isQuasiCompact_prod_self`: both
  statements.
* `CategoryTheory.Sheaf.isLocallySurjective_sigmaDesc_prodMap`: `∐ (A i ⨯ B j) ⟶ (∐ A) ⨯ (∐ B)` is
  a surjection.

## References

* [Stacks Project, Tag 0GMS](https://stacks.math.columbia.edu/tag/0GMS)
* [Stacks Project, Tag 0GMR](https://stacks.math.columbia.edu/tag/0GMR)
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w₂ w₁ v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The morphism `∐ (A i ⨯ B j) ⟶ (∐ A) ⨯ (∐ B)` of sheaves of sets is a surjection. -/
theorem isLocallySurjective_sigmaDesc_prodMap {ι ι' : Type max u v}
    (A : ι → Sheaf J (Type max u v)) (B : ι' → Sheaf J (Type max u v)) :
    IsLocallySurjective
      (Sigma.desc fun p : ι × ι' ↦ prod.map (Sigma.ι A p.1) (Sigma.ι B p.2)) := by
  refine (isLocallySurjective_sigmaDesc_iff _).2 ?_
  intro U s
  obtain ⟨T₁, hT₁, hc₁⟩ := exists_sigmaIota_section A
    ((Limits.prod.fst : (∐ A) ⨯ (∐ B) ⟶ ∐ A).hom.app (op U) s)
  obtain ⟨T₂, hT₂, hc₂⟩ := exists_sigmaIota_section B
    ((Limits.prod.snd : (∐ A) ⨯ (∐ B) ⟶ ∐ B).hom.app (op U) s)
  refine ⟨T₁ ⊓ T₂, J.intersection_covering hT₁ hT₂, ?_⟩
  intro V g hg
  obtain ⟨i, a, ha⟩ := hc₁ g hg.1
  obtain ⟨i', b, hb⟩ := hc₂ g hg.2
  refine ⟨(i, i'), sectionEquiv J
    (prod.lift ((sectionEquiv J).symm a) ((sectionEquiv J).symm b)), ?_⟩
  apply (sectionEquiv J).symm.injective
  rw [sectionEquiv_symm_comp, Equiv.symm_apply_apply, sectionEquiv_symm_map]
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.map_fst, prod.lift_fst_assoc, Category.assoc,
      ← sectionEquiv_symm_comp, ha, sectionEquiv_symm_map, sectionEquiv_symm_comp]
  · rw [Category.assoc, prod.map_snd, prod.lift_snd_assoc, Category.assoc,
      ← sectionEquiv_symm_comp, hb, sectionEquiv_symm_map, sectionEquiv_symm_comp]

/-- Let `A` and `B` be finite families of sheaves of sets. If all `A i ⨯ B j` are quasi-compact,
then so is `(∐ A) ⨯ (∐ B)`. -/
theorem isQuasiCompact_prod_sigmaObj {ι ι' : Type max u v} [Finite ι] [Finite ι']
    (A : ι → Sheaf J (Type max u v)) (B : ι' → Sheaf J (Type max u v))
    (h : ∀ i i', IsQuasiCompact (A i ⨯ B i')) :
    IsQuasiCompact ((∐ A) ⨯ (∐ B)) :=
  isQuasiCompact_of_isLocallySurjective _ (isLocallySurjective_sigmaDesc_prodMap A B)
    (isQuasiCompact_sigmaObj_of_finite (fun p : ι × ι' ↦ A p.1 ⨯ B p.2) fun p ↦ h p.1 p.2)

end CategoryTheory.Sheaf

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- If every covering of `U` has a refinement by a finite covering, then `U` is quasi-compact. -/
theorem isQuasiCompactObject_of_exists_finite_refinement {U : C}
    (h : ∀ 𝒰 : PreZeroHypercover.{max u v} U, 𝒰.sieve₀ ∈ J U →
      ∃ (𝒱 : PreZeroHypercover.{max u v} U) (_ : 𝒱.Hom 𝒰), 𝒱.sieve₀ ∈ J U ∧ Finite 𝒱.I₀) :
    J.IsQuasiCompactObject U := by
  intro 𝒰 h𝒰
  obtain ⟨𝒱, φ, h𝒱, hfin⟩ := h 𝒰 h𝒰
  exact ⟨𝒱, φ, h𝒱, Set.finite_range _⟩

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- If there is a surjection from a finite coproduct of sheaves `h_{V i}^#` with quasi-compact `V i`
to `h_U^# ⨯ h_{U'}^#`, then `h_U^# ⨯ h_{U'}^#` is quasi-compact. -/
theorem isQuasiCompact_prod_sheafifiedYoneda_of_isLocallySurjective {ι : Type max u v} [Finite ι]
    {U U' : C} (V : ι → C) (hV : ∀ i, J.IsQuasiCompactObject (V i))
    (φ : (∐ fun i ↦ (sheafifiedYoneda J).obj (V i)) ⟶
      (sheafifiedYoneda J).obj U ⨯ (sheafifiedYoneda J).obj U')
    (hφ : IsLocallySurjective φ) :
    IsQuasiCompact ((sheafifiedYoneda J).obj U ⨯ (sheafifiedYoneda J).obj U') :=
  isQuasiCompact_of_isLocallySurjective φ hφ
    (isQuasiCompact_sigmaObj_of_finite _ fun i ↦
      (J.isQuasiCompactObject_iff_isQuasiCompact_sheafifiedYoneda (V i)).1 (hV i))

/-- Let `h_W^# ⨯ h_{W'}^#` be quasi-compact for all `W, W'` in `B`. Then `K ⨯ K` is quasi-compact
for every finite coproduct `K` of sheaves `h_{U i}^#` with `U i` in `B`. -/
theorem isQuasiCompact_prod_self_sigmaSheafifiedYoneda {B : Set C} {ι : Type max u v} [Finite ι]
    (U : ι → C) (hU : ∀ i, U i ∈ B)
    (hB : ∀ W ∈ B, ∀ W' ∈ B,
      IsQuasiCompact ((sheafifiedYoneda J).obj W ⨯ (sheafifiedYoneda J).obj W')) :
    IsQuasiCompact ((∐ fun i ↦ (sheafifiedYoneda J).obj (U i)) ⨯
      (∐ fun i ↦ (sheafifiedYoneda J).obj (U i))) :=
  isQuasiCompact_prod_sigmaObj _ _ fun i i' ↦ hB _ (hU i) _ (hU i')

/-- If `∐ k, A ⟨i, k⟩ ⟶ G i` is a surjection for every `i`, then so is `∐ A ⟶ ∐ G`. -/
theorem isLocallySurjective_sigmaDesc_sigma {ι : Type max u v} {κ : ι → Type max u v}
    {A : (p : Σ i, κ i) → Sheaf J (Type max u v)} {Gm : ι → Sheaf J (Type max u v)}
    (ψ : ∀ p : Σ i, κ i, A p ⟶ Gm p.1)
    (hψ : ∀ i, IsLocallySurjective (Sigma.desc fun k : κ i ↦ ψ ⟨i, k⟩)) :
    IsLocallySurjective (Sigma.desc fun p : Σ i, κ i ↦ ψ p ≫ Sigma.ι Gm p.1) := by
  rw [isLocallySurjective_iff_epi]
  have hepi : ∀ i, Epi (Sigma.desc fun k : κ i ↦ ψ ⟨i, k⟩) := fun i ↦
    (isLocallySurjective_iff_epi _).1 (hψ i)
  refine ⟨fun {Z} a b hab ↦ Sigma.hom_ext _ _ fun i ↦ ?_⟩
  refine (cancel_epi (Sigma.desc fun k : κ i ↦ ψ ⟨i, k⟩)).1 (Sigma.hom_ext _ _ fun k ↦ ?_)
  have h := congrArg (fun m ↦ Sigma.ι A ⟨i, k⟩ ≫ m) hab
  simp only [Sigma.ι_comp_desc_assoc, Category.assoc] at h
  simp only [Sigma.ι_comp_desc_assoc]
  exact h

/-- If `G ⟶ *` is a surjection, then every object has a covering sieve over whose members `G` has
sections. -/
theorem exists_covering_nonempty_section {G : Sheaf J (Type max u v)}
    (hG : IsLocallySurjective (terminal.from G)) (W : C) :
    ∃ T ∈ J W, ∀ ⦃V : C⦄ (g : V ⟶ W), T.arrows g → Nonempty (G.obj.obj (op V)) := by
  refine ⟨Presheaf.imageSieve (terminal.from G).hom
      (sectionEquiv J (terminal.from ((sheafifiedYoneda J).obj W))),
    Presheaf.imageSieve_mem J (terminal.from G).hom _, fun V g hg ↦ ?_⟩
  obtain ⟨t, -⟩ := hg
  exact ⟨t⟩

/-- The set of the finite coproducts of the sheaves `h_U^#` with `U` in `B`. -/
def coveringSetOfObjects (J : GrothendieckTopology C) (B : Set C) :
    Set (Sheaf J (Type max u v)) :=
  {K | ∃ (ι : Type max u v) (_ : Finite ι) (U : ι → C),
    (∀ i, U i ∈ B) ∧ K = ∐ fun i ↦ (sheafifiedYoneda J).obj (U i)}

/-- Let `B` be a set of objects such that (a) there is a finite family `U` in `B` with `∐ h_{U i}^#
⟶ *` surjective, and (b) every covering of a member of `B` has a refinement by a finite covering
with members in `B`. If `G ⟶ *` is a surjection, then there is a morphism `K ⟶ G` with `K` in
`coveringSetOfObjects J B` and `K ⟶ *` surjective. -/
theorem exists_mem_coveringSetOfObjects {B : Set C}
    (ha : ∃ (ι : Type max u v) (_ : Finite ι) (U : ι → C), (∀ i, U i ∈ B) ∧
      IsLocallySurjective (terminal.from (∐ fun i ↦ (sheafifiedYoneda J).obj (U i))))
    (hb : ∀ U ∈ B, ∀ 𝒰 : PreZeroHypercover.{max u v} U, 𝒰.sieve₀ ∈ J U →
      ∃ (𝒱 : PreZeroHypercover.{max u v} U) (_ : 𝒱.Hom 𝒰),
        𝒱.sieve₀ ∈ J U ∧ Finite 𝒱.I₀ ∧ ∀ i, 𝒱.X i ∈ B)
    {G : Sheaf J (Type max u v)} (hG : IsLocallySurjective (terminal.from G)) :
    ∃ K ∈ coveringSetOfObjects J B, Nonempty (K ⟶ G) ∧
      IsLocallySurjective (terminal.from K) := by
  obtain ⟨ι₀, hι₀, U₀, hU₀B, hsurj⟩ := ha
  have key : ∀ j : ι₀, ∃ 𝒱 : PreZeroHypercover.{max u v} (U₀ j),
      𝒱.sieve₀ ∈ J (U₀ j) ∧ Finite 𝒱.I₀ ∧ (∀ b, 𝒱.X b ∈ B) ∧
        ∀ b, Nonempty (G.obj.obj (op (𝒱.X b))) := by
    intro j
    obtain ⟨T, hT, hTsec⟩ := exists_covering_nonempty_section hG (U₀ j)
    obtain ⟨A, X, r, hXr⟩ := Sieve.exists_eq_ofArrows T
    obtain ⟨𝒱, φ, h𝒱, hfin, hB⟩ :=
      hb (U₀ j) (hU₀B j) { I₀ := A, X := X, f := r }
        (show Sieve.ofArrows X r ∈ J (U₀ j) from hXr ▸ hT)
    refine ⟨𝒱, h𝒱, hfin, hB, fun b ↦ ?_⟩
    obtain ⟨t⟩ := hTsec (r (φ.s₀ b)) (by rw [hXr]; exact Sieve.ofArrows_mk X r _)
    exact ⟨G.obj.map (φ.h₀ b).op t⟩
  choose 𝒱 h𝒱cov h𝒱fin h𝒱B h𝒱sec using key
  refine ⟨∐ fun p : Σ j : ι₀, (𝒱 j).I₀ ↦ (sheafifiedYoneda J).obj ((𝒱 p.1).X p.2),
    ⟨Σ j : ι₀, (𝒱 j).I₀, inferInstance, fun p ↦ (𝒱 p.1).X p.2,
      fun p ↦ h𝒱B p.1 p.2, rfl⟩,
    ⟨Sigma.desc fun p ↦ (sectionEquiv J).symm (h𝒱sec p.1 p.2).some⟩, ?_⟩
  have : IsLocallySurjective
      (Sigma.desc fun p : Σ j : ι₀, (𝒱 j).I₀ ↦
        (sheafifiedYoneda J).map ((𝒱 p.1).f p.2) ≫
          Sigma.ι (fun j : ι₀ ↦ (sheafifiedYoneda J).obj (U₀ j)) p.1) :=
    isLocallySurjective_sigmaDesc_sigma _ fun j ↦
      (DCAG.Sites.QuasiCompactCriterion.isLocallySurjective_sigmaDesc_sheafifiedYoneda_map_iff ((𝒱
        j).f)).2 (h𝒱cov j)
  have := hsurj
  rw [← terminal.comp_from (Sigma.desc fun p : Σ j : ι₀, (𝒱 j).I₀ ↦
    (sheafifiedYoneda J).map ((𝒱 p.1).f p.2) ≫
      Sigma.ι (fun j : ι₀ ↦ (sheafifiedYoneda J).obj (U₀ j)) p.1)]
  infer_instance

/-- If `h_W^# ⨯ h_{W'}^#` is quasi-compact for all `W, W'` in `B`, then `K ⨯ K` is quasi-compact for
every `K` in `coveringSetOfObjects J B`. -/
theorem isQuasiCompact_prod_self_of_mem_coveringSetOfObjects {B : Set C}
    (hB : ∀ W ∈ B, ∀ W' ∈ B,
      IsQuasiCompact ((sheafifiedYoneda J).obj W ⨯ (sheafifiedYoneda J).obj W'))
    {K : Sheaf J (Type max u v)} (hK : K ∈ coveringSetOfObjects J B) :
    IsQuasiCompact (K ⨯ K) := by
  obtain ⟨ι, hfin, U, hUB, rfl⟩ := hK
  exact isQuasiCompact_prod_self_sigmaSheafifiedYoneda U hUB hB

/-- Let `B` be a set of objects of a site such that (a) there is a finite family `U` in `B` with `∐
h_{U i}^# ⟶ *` surjective, (b) every covering of a member of `B` has a refinement by a finite
covering with members in `B`, and (c) for `U, U'` in `B` there is a finite family `V` in `B` with
morphisms to `U` and `U'` such that `∐ h_{V i}^# ⟶ h_U^# ⨯ h_{U'}^#` is surjective. Then there is a
set `S` of sheaves of sets such that every `G` with `G ⟶ *` surjective receives a morphism from some
`K` in `S` with `K ⟶ *` surjective, and `K ⨯ K` is quasi-compact for every `K` in `S`. -/
@[stacks 0GMS "case (2)"]
theorem exists_set_isLocallySurjective_and_isQuasiCompact_prod_self {B : Set C}
    (ha : ∃ (ι : Type max u v) (_ : Finite ι) (U : ι → C), (∀ i, U i ∈ B) ∧
      IsLocallySurjective (terminal.from (∐ fun i ↦ (sheafifiedYoneda J).obj (U i))))
    (hb : ∀ U ∈ B, ∀ 𝒰 : PreZeroHypercover.{max u v} U, 𝒰.sieve₀ ∈ J U →
      ∃ (𝒱 : PreZeroHypercover.{max u v} U) (_ : 𝒱.Hom 𝒰),
        𝒱.sieve₀ ∈ J U ∧ Finite 𝒱.I₀ ∧ ∀ i, 𝒱.X i ∈ B)
    (hc : ∀ U ∈ B, ∀ U' ∈ B, ∃ (ι : Type max u v) (_ : Finite ι) (V : ι → C)
      (a : ∀ i, V i ⟶ U) (b : ∀ i, V i ⟶ U'), (∀ i, V i ∈ B) ∧
        IsLocallySurjective (Sigma.desc fun i ↦
          prod.lift ((sheafifiedYoneda J).map (a i)) ((sheafifiedYoneda J).map (b i)))) :
    ∃ S : Set (Sheaf J (Type max u v)),
      (∀ G : Sheaf J (Type max u v), IsLocallySurjective (terminal.from G) →
          ∃ K ∈ S, Nonempty (K ⟶ G) ∧ IsLocallySurjective (terminal.from K)) ∧
        ∀ K ∈ S, IsQuasiCompact (K ⨯ K) := by
  have hqcobj : ∀ U ∈ B, J.IsQuasiCompactObject U := fun U hU ↦
    GrothendieckTopology.isQuasiCompactObject_of_exists_finite_refinement fun 𝒰 h𝒰 ↦ by
      obtain ⟨𝒱, φ, h𝒱, hfin, -⟩ := hb U hU 𝒰 h𝒰
      exact ⟨𝒱, φ, h𝒱, hfin⟩
  have hB : ∀ W ∈ B, ∀ W' ∈ B,
      IsQuasiCompact ((sheafifiedYoneda J).obj W ⨯ (sheafifiedYoneda J).obj W') := by
    intro W hW W' hW'
    obtain ⟨ι, hfin, V, a, b, hVB, hls⟩ := hc W hW W' hW'
    exact isQuasiCompact_prod_sheafifiedYoneda_of_isLocallySurjective V
      (fun i ↦ hqcobj _ (hVB i)) _ hls
  exact ⟨coveringSetOfObjects J B, fun _ hG ↦ exists_mem_coveringSetOfObjects ha hb hG,
    fun _ hK ↦ isQuasiCompact_prod_self_of_mem_coveringSetOfObjects hB hK⟩

end CategoryTheory.Sheaf
