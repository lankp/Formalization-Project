/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/QuadrupleGlueInputs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.TwistingLocal
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleClass

/-!
# Quadruples on an open covering: comparison and surjectivity

Let `f : T ⟶ S` be a morphism, `𝒜` a graded algebra on `S` and `W_i` opens of `T`. Let quadruples
`P_i` over the restrictions of `f` to `W_i` be strictly equivalent on the intersections. The
isomorphisms of their invertible sheaves are given on every scheme over two of the opens, and they
satisfy the cocycle condition. A component of a map `ψ` on `T` is surjective if it is so on an open
covering.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.chartWitness`: the isomorphism of the
  inverse images of the invertible sheaves of `P_i` and `P_j`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.strictlyEquivalentOver_of_common`: the
  strict equivalence on a scheme over two of the opens.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.chartWitness_trans`: the cocycle
  condition.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.epi_of_pullbackFamily_epi_cover`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.epi_of_pullbackFamily_comp_epi_cover`: surjectivity
  is local.

## References

* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

open AlgebraicGeometry DCAG.RingedSpace

universe v u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S : Scheme.{u}}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

/-! ### Coverings -/

/-- The images of the inclusions of opens that cover `T` cover `T`. -/
theorem iSup_opensRange_ι_eq_top {T : Scheme.{u}} {ι : Type*} (W : ι → T.Opens)
    (hW : ∀ x : T, ∃ a, x ∈ W a) : ⨆ a, ((W a).ι).opensRange = ⊤ := by
  refine top_le_iff.mp fun x _ ↦ Opens.mem_iSup.mpr ?_
  obtain ⟨a, ha⟩ := hW x
  exact ⟨a, by rwa [Scheme.Opens.opensRange_ι]⟩

namespace Quadruple

/-! ### The comparison of the invertible sheaves -/

/-- Let `a : Y ⟶ W_i` and `b : Y ⟶ W_j` have the same composite to `T`. The inverse images of `P_i`
under `a` and of `P_j` under `b` are strictly equivalent. -/
theorem strictlyEquivalentOver_of_common {T : Scheme.{u}} (f : T ⟶ S) {ι : Type*}
    (W : ι → T.Opens) (P : (a : ι) → Quadruple ((W a).ι ≫ f) A d)
    (hP : ∀ a b, StrictlyEquivalentOver (overlapBase_eq f W a b)
      ((P a).pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)))
      ((P b).pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b))))
    {Y : Scheme.{u}} (i j : ι) (a : Y ⟶ (W i).toScheme) (b : Y ⟶ (W j).toScheme)
    (hab : a ≫ (W i).ι = b ≫ (W j).ι) :
    StrictlyEquivalentOver
      (show a ≫ ((W i).ι ≫ f) = b ≫ ((W j).ι ≫ f) by
        rw [← Category.assoc, ← Category.assoc, hab])
      ((P i).pullback a) ((P j).pullback b) := by
  obtain ⟨c, ha, hb⟩ : ∃ c : Y ⟶ (W i ⊓ W j).toScheme,
      c ≫ T.homOfLE (inf_le_left : W i ⊓ W j ≤ W i) = a ∧
        c ≫ T.homOfLE (inf_le_right : W i ⊓ W j ≤ W j) = b :=
    ⟨(isPullback_opens_inf (W i) (W j)).lift a b hab,
      (isPullback_opens_inf (W i) (W j)).lift_fst a b hab,
      (isPullback_opens_inf (W i) (W j)).lift_snd a b hab⟩
  subst ha
  subst hb
  have E1 : StrictlyEquivalentOver (rfl : (c ≫ T.homOfLE (inf_le_left : W i ⊓ W j ≤ W i)) ≫
        ((W i).ι ≫ f) = _)
      ((P i).pullback (c ≫ T.homOfLE (inf_le_left : W i ⊓ W j ≤ W i)))
      (((P i).pullback (T.homOfLE (inf_le_left : W i ⊓ W j ≤ W i))).pullback c) :=
    (strictlyEquivalentOver_rfl_iff _ _).mpr
      (strictlyEquivalent_equivalence.symm
        (strictlyEquivalent_pullback_comp (P i) (T.homOfLE inf_le_left) c))
  have E2 := (hP i j).pullback c
  have E3 : StrictlyEquivalentOver (rfl : (c ≫ T.homOfLE (inf_le_right : W i ⊓ W j ≤ W j)) ≫
        ((W j).ι ≫ f) = _)
      (((P j).pullback (T.homOfLE (inf_le_right : W i ⊓ W j ≤ W j))).pullback c)
      ((P j).pullback (c ≫ T.homOfLE (inf_le_right : W i ⊓ W j ≤ W j))) :=
    (strictlyEquivalentOver_rfl_iff _ _).mpr
      (strictlyEquivalent_pullback_comp (P j) (T.homOfLE inf_le_right) c)
  exact (E1.trans E2).trans E3

/-- Let `a : Y ⟶ W_i` and `b : Y ⟶ W_j` have the same composite to `T`. This is the isomorphism from
the inverse image of the invertible sheaf of `P_i` under `a` to that of `P_j` under `b`. -/
def chartWitness {T : Scheme.{u}} (f : T ⟶ S) {ι : Type*}
    (W : ι → T.Opens) (P : (a : ι) → Quadruple ((W a).ι ≫ f) A d)
    (hP : ∀ a b, StrictlyEquivalentOver (overlapBase_eq f W a b)
      ((P a).pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)))
      ((P b).pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b))))
    {Y : Scheme.{u}} (i j : ι) (a : Y ⟶ (W i).toScheme) (b : Y ⟶ (W j).toScheme)
    (hab : a ≫ (W i).ι = b ≫ (W j).ι) :
    (pullbackFunctor (ringedSpaceHom a)).obj (P i).L ≅
      (pullbackFunctor (ringedSpaceHom b)).obj (P j).L :=
  pullbackWitness (strictlyEquivalentOver_of_common f W P hP i j a b hab)

/-- The isomorphisms of the inverse images of the invertible sheaves on a scheme over three of the
opens satisfy the cocycle condition. -/
theorem chartWitness_trans {T : Scheme.{u}} (f : T ⟶ S) {ι : Type*}
    (W : ι → T.Opens) (P : (a : ι) → Quadruple ((W a).ι ≫ f) A d)
    (hP : ∀ a b, StrictlyEquivalentOver (overlapBase_eq f W a b)
      ((P a).pullback (T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a)))
      ((P b).pullback (T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b))))
    {Y : Scheme.{u}} (i j k : ι) (a : Y ⟶ (W i).toScheme) (b : Y ⟶ (W j).toScheme)
    (c : Y ⟶ (W k).toScheme) (hab : a ≫ (W i).ι = b ≫ (W j).ι)
    (hbc : b ≫ (W j).ι = c ≫ (W k).ι) :
    chartWitness f W P hP i j a b hab ≪≫ chartWitness f W P hP j k b c hbc =
      chartWitness f W P hP i k a c (hab.trans hbc) :=
  pullbackWitness_trans _ _ _

end Quadruple

/-! ### Surjectivity is local -/

section Epi

variable {T S' : Scheme.{u}} {f : T ⟶ S'}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S'.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- If the inverse images of a component of degree `n` on an open covering of `T` are epimorphisms,
then it is an epimorphism. -/
theorem epi_of_pullbackFamily_epi_cover
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    {I : Type v} {X : I → Scheme.{u}} (g : ∀ k, X k ⟶ T) [∀ k, IsOpenImmersion (g k)]
    (hg : ⨆ k, (g k).opensRange = ⊤) (n : ℤ)
    (h : ∀ k : I, Epi (pullbackFamily app (g k) n)) : Epi (app n) := by
  refine DCAG.Descent.epi_of_pullback_map_epi g hg (app n) fun k ↦ ?_
  have hk := h k
  rw [pullbackFamily] at hk
  have h1 := epi_of_epi (compComparison (g k) f (A.piece (n * d)))
    ((pullbackFunctor (ringedSpaceHom (g k))).map (app n) ≫ laurentPullback (g k) L n)
  have : IsIso (laurentPullback (g k) L n) := isIso_laurentPullback _ _ _
  exact (epi_comp_iff_of_isIso _ (laurentPullback (g k) L n)).mp h1

/-- If the inverse images of a component of degree `n` on an open covering of `T`, followed by
isomorphisms, are epimorphisms, then it is an epimorphism. -/
theorem epi_of_pullbackFamily_comp_epi_cover
    (app : ∀ i : ℤ,
      (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * d)) ⟶ (laurent L).piece i)
    {I : Type v} {X : I → Scheme.{u}} (g : ∀ k, X k ⟶ T) [∀ k, IsOpenImmersion (g k)]
    (hg : ⨆ k, (g k).opensRange = ⊤) (n : ℤ)
    (Q : ∀ k : I, SheafOfModules.{u} (structureRingSheaf (X k).toRingedSpace))
    (u : ∀ k : I,
      (laurent ((pullbackFunctor (ringedSpaceHom (g k))).obj L)).piece n ⟶ Q k)
    [∀ k : I, IsIso (u k)]
    (h : ∀ k : I, Epi (pullbackFamily app (g k) n ≫ u k)) : Epi (app n) := by
  exact epi_of_pullbackFamily_epi_cover app g hg n fun k ↦ (epi_comp_iff_of_isIso _ _).mp (h k)

end Epi

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
