/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/QuasiCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.QuasiCompact.LocallySurjectiveTransfer
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite coproducts of quasi-compact sheaves

## Main results

* `CategoryTheory.Sheaf.exists_sigmaIota_section`: a section of a coproduct of sheaves of sets
  lies locally in one summand.
* `CategoryTheory.Sheaf.isQuasiCompact_sigmaObj_of_finite`: a finite coproduct of quasi-compact
  sheaves of sets is quasi-compact.

## References

* [Stacks Project, Tag 00WI](https://stacks.math.columbia.edu/tag/00WI)
* [Stacks Project, Tag 0GMQ](https://stacks.math.columbia.edu/tag/0GMQ)
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The injections of a coproduct of sheaves of sets are jointly surjective. -/
theorem isLocallySurjective_sigmaDesc_sigmaIota {ι : Type max u v}
    (A : ι → Sheaf J (Type max u v)) :
    IsLocallySurjective (Sigma.desc (Sigma.ι A)) := by
  have h : Sigma.desc (Sigma.ι A) = 𝟙 (∐ A) :=
    Sigma.hom_ext _ _ fun i ↦ by rw [Sigma.ι_comp_desc, Category.comp_id]
  rw [h]
  infer_instance

/-- For a section `s` over `U` of a coproduct of sheaves of sets there is a covering sieve of `U`
such that the restriction of `s` along every member of it is a section of one summand. -/
theorem exists_sigmaIota_section {ι : Type max u v} (A : ι → Sheaf J (Type max u v)) {U : C}
    (s : (∐ A).obj.obj (op U)) :
    ∃ T ∈ J U, ∀ ⦃V : C⦄ (g : V ⟶ U), T.arrows g →
      ∃ (i : ι) (t : (A i).obj.obj (op V)),
        (Sigma.ι A i).hom.app (op V) t = (∐ A).obj.map g.op s :=
  (isLocallySurjective_sigmaDesc_iff (Sigma.ι A)).1
    (isLocallySurjective_sigmaDesc_sigmaIota A) s

/-- A coproduct of finitely many quasi-compact sheaves of sets is quasi-compact. The source asks for
at least one summand. -/
@[stacks 0GMQ, sga "4 VI 1.4" "partial"]
theorem isQuasiCompact_sigmaObj_of_finite {ι : Type max u v} [Finite ι]
    (A : ι → Sheaf J (Type max u v)) (hA : ∀ i, IsQuasiCompact (A i)) :
    IsQuasiCompact (∐ A) := by
  intro I G f hf
  choose T hTfin hT using fun i ↦ hA i I _ _
    (isLocallySurjective_sigmaDesc_pullback_snd (Sigma.ι A i) f hf)
  refine ⟨⋃ i, T i, Set.finite_iUnion hTfin, (isLocallySurjective_sigmaDesc_iff _).2 fun U s ↦ ?_⟩
  obtain ⟨S, hS, hs⟩ := exists_sigmaIota_section A s
  refine ⟨(⨆ k : ↥(⋃ i, T i), Subfunctor.range (f k.1).hom).sieveOfSection s,
    J.transitive hS _ fun V g hg ↦ ?_, fun V g hg ↦ ?_⟩
  · obtain ⟨i, t, ht⟩ := hs g hg
    obtain ⟨S', hS', ht'⟩ := (isLocallySurjective_sigmaDesc_iff _).1 (hT i) t
    refine J.superset_covering (fun W h hh ↦ ?_) hS'
    obtain ⟨⟨k, hk⟩, z, hz⟩ := ht' h hh
    have h₁ : (f k).hom.app (op W) ((pullback.fst (f k) (Sigma.ι A i)).hom.app (op W) z) =
        (Sigma.ι A i).hom.app (op W) ((pullback.snd (f k) (Sigma.ι A i)).hom.app (op W) z) :=
      ConcreteCategory.congr_hom (congrArg (fun φ : pullback (f k) (Sigma.ι A i) ⟶ ∐ A ↦
        φ.hom.app (op W)) pullback.condition) z
    change (∐ A).obj.map (h ≫ g).op s ∈ _
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    refine ⟨⟨k, Set.mem_iUnion.2 ⟨i, hk⟩⟩, (pullback.fst (f k) (Sigma.ι A i)).hom.app (op W) z, ?_⟩
    rw [h₁, hz, NatTrans.naturality_apply (Sigma.ι A i).hom h.op t, ht, op_comp,
      Functor.map_comp_apply]
  · change (∐ A).obj.map g.op s ∈ _ at hg
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hg
    obtain ⟨k, z, hz⟩ := hg
    exact ⟨k, z, hz⟩

end CategoryTheory.Sheaf
