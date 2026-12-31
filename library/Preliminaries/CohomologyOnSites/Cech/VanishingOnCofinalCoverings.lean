/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/VanishingOnCofinalCoverings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.CohomologyOnSites.Cech.ComplexOfAFamily
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
import Preliminaries.CohomologyOnSites.Cech.FirstVanishingAndSections
import Preliminaries.CohomologyOnSites.Cech.InjectivePresheafVanishing
import Preliminaries.Tags.StacksAttribute

/-!
# Vanishing of cohomology from the vanishing of Čech cohomology

Let `B` be a set of objects of a site, and choose coverings such that the chosen coverings of each
object of `B` are cofinal and such that their members and the fibre products of these are again in
`B`. If the Čech cohomology of a sheaf of abelian groups `F` for the chosen coverings vanishes in
positive degrees, then so does the cohomology of `F` over each object of `B`.

## Main results

* `DCAG.CechSite.sheafCohomology_isZero_of_cechCohomology_isZero`: the result for a small site.
* `DCAG.CechSite.sheafCohomology_isZero_of_cechCohomology_isZero_of_enoughInjectives`: the result
  for a site whose sheaves of abelian groups have enough injectives.

## References

* [Stacks Project, Tag 03F9](https://stacks.math.columbia.edu/tag/03F9)
-/

@[expose] public section

universe x w v u a

namespace DCAG.CechSite

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Abelian

section Extension

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}]

/-- The morphisms from the free sheaf on `V` to `A` are the sections of `A` over `V`. -/
private noncomputable def homFreeEquiv (V : C) (A : Sheaf J AddCommGrpCat.{v}) :
    ((presheafToSheaf J AddCommGrpCat.{v}).obj (yoneda.obj V ⋙ AddCommGrpCat.free) ⟶ A) ≃
      A.obj.obj (op V) :=
  ((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv _ A).trans
    (((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv (yoneda.obj V) A.obj).trans yonedaEquiv)

private theorem homFreeEquiv_comp {V : C} {A B : Sheaf J AddCommGrpCat.{v}}
    (f : (presheafToSheaf J AddCommGrpCat.{v}).obj (yoneda.obj V ⋙ AddCommGrpCat.free) ⟶ A)
    (g : A ⟶ B) : homFreeEquiv V B (f ≫ g) = g.hom.app (op V) (homFreeEquiv V A f) :=
  (congrArg (fun k ↦ yonedaEquiv ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _ k))
    ((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv_naturality_right f g)).trans
    ((congrArg yonedaEquiv ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv_naturality_right
      _ g.hom)).trans (yonedaEquiv_comp _ _))

variable [HasExt.{x} (Sheaf J AddCommGrpCat.{v})] {S : ShortComplex (Sheaf J AddCommGrpCat.{v})}

/-- Let `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` be exact with `I` injective. If the connecting homomorphism from
`Hⁿ(V, Q)` vanishes, then `Hⁿ⁺¹(V, F) = 0`. -/
private theorem isZero_H'_succ (hS : S.ShortExact) [Injective S.X₂] (V : C) (n : ℕ)
    (h : ∀ q : Ext ((presheafToSheaf J AddCommGrpCat.{v}).obj (yoneda.obj V ⋙ AddCommGrpCat.free))
      S.X₃ n, q.comp hS.extClass rfl = 0) : IsZero (S.X₁.H' (n + 1) V) :=
  @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_of_forall_eq 0 fun z ↦ by
    obtain ⟨q, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS z (Ext.eq_zero_of_injective _) rfl
    exact h q)

/-- Let `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` be exact with `I` injective. If `I(V) ⟶ Q(V)` is surjective, then
`H¹(V, F) = 0`. -/
private theorem isZero_H'_one (hS : S.ShortExact) [Injective S.X₂] (V : C)
    (h : Function.Surjective (S.g.hom.app (op V))) : IsZero (S.X₁.H' 1 V) :=
  isZero_H'_succ hS V 0 fun q ↦ by
    obtain ⟨i, hi⟩ := h (homFreeEquiv V S.X₃ (Ext.addEquiv₀ q))
    have hq : q = Ext.mk₀ ((homFreeEquiv V S.X₂).symm i ≫ S.g) := by
      refine (Ext.mk₀_addEquiv₀_apply q).symm.trans
        (congrArg _ ((homFreeEquiv V S.X₃).injective ?_))
      rw [homFreeEquiv_comp, Equiv.apply_symm_apply, hi]
    rw [hq, ← Ext.mk₀_comp_mk₀_assoc]
    simp

end Extension

/-- Let `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` be an exact sequence of sheaves with `I` injective, and let
`{U_i ⟶ U}` be a family such that `I ⟶ Q` is surjective over all fibre products of the `U_i`. If the
Čech cohomology of `F` vanishes in positive degrees, then so does that of `Q`. -/
private theorem isZero_cechCohomology_cokernel {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{max v w a}]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{max v w a})} (hS : S.ShortExact) [Injective S.X₂]
    {U : C} (E : PreZeroHypercover.{w} U)
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun a ↦ Over.mk (E.f (i a)))]
    (hg : ∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), Function.Surjective
      (S.g.hom.app (op (∏ᶜ fun k ↦ Over.mk (E.f (i k))).left)))
    (hF : ∀ n, 0 < n → IsZero (cechCohomology E S.X₁.obj n)) (n : ℕ) (hn : 0 < n) :
    IsZero (cechCohomology E S.X₃.obj n) := by
  let T := sheafToPresheaf J AddCommGrpCat.{max v w a} ⋙ cechComplexFunctor E
  have := hS.mono_f
  have hT : (S.map T).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun m ↦
      { exact := hS.exact.map_of_mono_of_preservesKernel (T ⋙ HomologicalComplex.eval _ _ m)
          hS.mono_f inferInstance
        mono_f := inferInstanceAs (Mono ((T ⋙ HomologicalComplex.eval _ _ m).map S.f))
        epi_g := (AddCommGrpCat.epi_iff_surjective _).2 fun c ↦ by
          choose y hy using fun i ↦ hg m i (cechComplexπ E S.X₃.obj m i c)
          obtain ⟨x, hx⟩ := exists_cechComplexπ_eq E S.X₂.obj m y
          exact ⟨x, cechComplex_ext fun i ↦ (ConcreteCategory.congr_hom
            (cechComplexFunctor_map_f_comp_π E S.g.hom m i) x).trans
              ((congrArg _ (hx i)).trans (hy i))⟩ }
  have : Injective S.X₂.obj :=
    (sheafificationAdjunction J AddCommGrpCat.{max v w a}).map_injective S.X₂ inferInstance
  exact (hT.homology_exact₃ n (n + 1) (by simp)).isZero_X₂
    ((isZero_cechCohomology_of_injective.{w, v, u, a} E S.X₂.obj n hn).eq_of_src _ _)
    ((hF (n + 1) n.succ_pos).eq_of_tgt _ _)

/-- In an abelian category with enough injectives every object `G` is the first term of a short
exact sequence whose second term is injective. -/
private theorem exists_shortExact_injective {A : Type*} [Category* A] [Abelian A]
    [EnoughInjectives A] (G : A) :
    ∃ S : ShortComplex A, S.ShortExact ∧ Injective S.X₂ ∧ S.X₁ = G := by
  obtain ⟨I⟩ := EnoughInjectives.presentation G
  have := I.mono
  exact ⟨.mk I.f (cokernel.π I.f) (cokernel.condition _),
    { exact := ShortComplex.exact_cokernel _ }, I.injective, rfl⟩

/-- Let `B` be a set of objects of a site whose sheaves of abelian groups have enough injectives.
Choose coverings such that those of each object of `B` are cofinal and such that their members and
the fibre products of these are in `B`. If the Čech cohomology of `F` for the chosen coverings
vanishes in positive degrees, then so does the cohomology of `F` over each object of `B`. -/
theorem sheafCohomology_isZero_of_cechCohomology_isZero_of_enoughInjectives
    {C : Type u} [Category.{max v w} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max v w}]
    [HasExt.{x} (Sheaf J AddCommGrpCat.{max v w})]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{max v w})]
    (B : Set C)
    (Cov : ∀ U : C,
      Set { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U })
    (hProducts : ∀ {U : C}
      (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }),
      E ∈ Cov U → ∀ (p : ℕ) (i : Fin (p + 1) → E.1.I₀),
        HasProduct (fun a ↦ Over.mk (E.1.f (i a))))
    (hCovObjects : ∀ {U : C}
      (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }) (hE : E ∈ Cov U),
      U ∈ B ∧ (∀ i, E.1.X i ∈ B) ∧
        ∀ (p : ℕ) (i : Fin (p + 1) → E.1.I₀),
          letI : ∀ (q : ℕ) (j : Fin (q + 1) → E.1.I₀),
            HasProduct (fun a ↦ Over.mk (E.1.f (j a))) := hProducts E hE
          (∏ᶜ (fun a ↦ Over.mk (E.1.f (i a)))).left ∈ B)
    (hCovCofinal : ∀ U ∈ B, ∀ R ∈ J U,
      ∃ (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }),
        E ∈ Cov U ∧ E.1.sieve₀ ≤ R)
    (F : Sheaf J AddCommGrpCat.{max v w})
    (hCech : ∀ {U : C}
      (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }) (hE : E ∈ Cov U)
      (p : ℕ), 0 < p →
        letI : ∀ (q : ℕ) (i : Fin (q + 1) → E.1.I₀),
          HasProduct (fun a ↦ Over.mk (E.1.f (i a))) := hProducts E hE
        IsZero (cechCohomology E.1 F.obj p))
    (U : C) (hU : U ∈ B) (p : ℕ) (hp : 0 < p) :
    IsZero (Sheaf.H' F p U) := by
  have hsurj (S : ShortComplex (Sheaf J AddCommGrpCat.{max v w})) (hS : S.ShortExact)
      (hF : ∀ {U : C} (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }) (hE : E ∈ Cov U),
        letI := hProducts E hE
        IsZero (cechCohomology E.1 S.X₁.obj 1)) (V : C) (hV : V ∈ B) :
      Function.Surjective (S.g.hom.app (op V)) := by
    refine surjective_on_sections_of_isZero_cechCohomology.{w, max v w, u, v} J S hS V
      {E | ∃ h : E.sieve₀ ∈ J V, ⟨E, h⟩ ∈ Cov V} (fun _ h ↦ h.1)
      (fun R hR ↦ (hCovCofinal V hV R hR).elim fun E h ↦ ⟨E.1, ⟨E.2, h.1⟩, h.2⟩)
      (fun E h ↦ hProducts ⟨E, h.1⟩ h.2) fun E h ↦ ?_
    exact hF ⟨E, h.1⟩ h.2
  induction p, hp using Nat.le_induction generalizing F U with
  | base =>
    obtain ⟨S, hS, _, rfl⟩ := exists_shortExact_injective F
    exact isZero_H'_one hS U (hsurj S hS (fun E hE ↦ hCech E hE 1 one_pos) U hU)
  | succ n hn ih =>
    obtain ⟨S, hS, _, rfl⟩ := exists_shortExact_injective F
    have hsurj := hsurj S hS (fun E hE ↦ hCech E hE 1 one_pos)
    have hQ : IsZero (S.X₃.H' n U) := ih S.X₃ (fun E hE m hm ↦
      letI := hProducts E hE
      isZero_cechCohomology_cokernel.{w, max v w, u, v} hS E.1
        (fun k i ↦ hsurj _ ((hCovObjects E hE).2.2 k i)) (hCech E hE) m hm) U hU
    exact isZero_H'_succ hS U n fun q ↦
      (congrArg (Ext.comp · hS.extClass rfl) ((AddCommGrpCat.subsingleton_of_isZero hQ).elim q
        (0 : Ext _ S.X₃ n))).trans (Ext.zero_comp _ _ _ _ _)

/-- Let `B` be a set of objects of a small site. Choose coverings such that those of each object of
`B` are cofinal and such that their members and the fibre products of these are in `B`. If the Čech
cohomology of `F` for the chosen coverings vanishes in positive degrees, then so does the cohomology
of `F` over each object of `B`. -/
@[stacks 03F9]
theorem sheafCohomology_isZero_of_cechCohomology_isZero
    {C : Type u} [Category.{max v w} C] [Small.{max v w} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max v w}]
    [HasExt.{x} (Sheaf J AddCommGrpCat.{max v w})]
    (B : Set C)
    (Cov : ∀ U : C,
      Set { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U })
    (hProducts : ∀ {U : C}
      (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }),
      E ∈ Cov U → ∀ (p : ℕ) (i : Fin (p + 1) → E.1.I₀),
        HasProduct (fun a ↦ Over.mk (E.1.f (i a))))
    (hCovObjects : ∀ {U : C}
      (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }) (hE : E ∈ Cov U),
      U ∈ B ∧ (∀ i, E.1.X i ∈ B) ∧
        ∀ (p : ℕ) (i : Fin (p + 1) → E.1.I₀),
          letI : ∀ (q : ℕ) (j : Fin (q + 1) → E.1.I₀),
            HasProduct (fun a ↦ Over.mk (E.1.f (j a))) := hProducts E hE
          (∏ᶜ (fun a ↦ Over.mk (E.1.f (i a)))).left ∈ B)
    (hCovCofinal : ∀ U ∈ B, ∀ R ∈ J U,
      ∃ (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }),
        E ∈ Cov U ∧ E.1.sieve₀ ≤ R)
    (F : Sheaf J AddCommGrpCat.{max v w})
    (hCech : ∀ {U : C}
      (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }) (hE : E ∈ Cov U)
      (p : ℕ), 0 < p →
        letI : ∀ (q : ℕ) (i : Fin (q + 1) → E.1.I₀),
          HasProduct (fun a ↦ Over.mk (E.1.f (i a))) := hProducts E hE
        IsZero (cechCohomology E.1 F.obj p))
    (U : C) (hU : U ∈ B) (p : ℕ) (hp : 0 < p) :
    IsZero (Sheaf.H' F p U) := by
  have : IsGrothendieckAbelian.{max v w} (Sheaf J AddCommGrpCat.{max v w}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{max v w} J AddCommGrpCat.{max v w}
  exact sheafCohomology_isZero_of_cechCohomology_isZero_of_enoughInjectives J B Cov
    hProducts hCovObjects hCovCofinal F hCech U hU p hp

end DCAG.CechSite
