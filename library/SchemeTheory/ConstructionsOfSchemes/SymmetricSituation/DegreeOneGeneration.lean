/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricSituation/DegreeOneGeneration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.DegreeOneGeneration
public import SchemeTheory.ConstructionsOfSchemes.SymmetricFree.Presentation

/-!
# The symmetric algebra of a quasi-coherent module is generated in degree one

Let `F` be a quasi-coherent module on a scheme `X`.  On an affine open `U` the graded ring
`⨁ Symⁿ(F)(U)` is generated in degree one over its degree-zero part.  A section of `Symⁿ(F)` is
locally the image of an element of `Symⁿ_{𝒪(V)}(F(V))`, which is a combination of products of `n`
elements of `F(V)`.

## Main definitions

* `PresheafOfModules.symmetricAlgebraProd`: the product of `n` local sections of `F` in the
  symmetric power.
* `DCAG.RelativeProj.symmetricSituationUnit`: the map from `Symᵈ_{𝒪(V)}(F(V))` to the sections of
  `Symᵈ(F)`.

## Main results

* `PresheafOfModules.mem_span_range_symmetricAlgebraProd`: the products of `n` sections span the
  symmetric power.
* `DCAG.RelativeProj.isLocallyDegreeOneGenerated_symmetricSituation`: `Sym(F)` is locally generated
  in degree one.
* `DCAG.RelativeProj.adjoin_sectionRingGrading_one_eq_top_symmetricSituationOfQuasicoherent`: the
  statement on affine opens.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open PresheafOfModules (symPowInt symPowIntGradedAlgebra symPowIntGen
  symPowIntOne sheafifyUnit sheafifyRestrict symPowIntVal
  symPowIntVal_injective)

universe v u w

/-- If a submodule `p` contains `S` and lies in the span of `S`, every element of `p` lies in the
span in `p` of the preimage of `S`. -/
theorem Submodule.mem_span_preimage_subtype {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (p : Submodule R M) (S : Set M) (hS : S ⊆ (p : Set M))
    (hp : (p : Set M) ⊆ Submodule.span R S) (m : p) :
    m ∈ Submodule.span R (p.subtype ⁻¹' S) := by
  have himg : p.subtype '' (p.subtype ⁻¹' S) = S :=
    Set.image_preimage_eq_of_subset (by simpa using hS)
  have hmap : (Submodule.span R (p.subtype ⁻¹' S)).map p.subtype = Submodule.span R S := by
    rw [Submodule.map_span, himg]
  have hmem : (m : M) ∈ (Submodule.span R (p.subtype ⁻¹' S)).map p.subtype := by
    rw [hmap]; exact hp m.2
  obtain ⟨y, hy, hym⟩ := hmem
  exact (Subtype.ext hym : y = m) ▸ hy

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{w} (O ⋙ forget₂ _ RingCat))

/-- The product of `n` local sections of `F`, as a section of the presheaf of symmetric powers. -/
noncomputable def symmetricAlgebraProd (n : ℕ) (Y : Cᵒᵖ) (t : Fin n → F.obj Y) :
    (symPowInt (n : ℤ) F).obj Y :=
  ⟨∏ i : Fin n, SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y) (t i),
    SymmetricAlgebra.prod_ι_mem _ t⟩

/-- The section `symmetricAlgebraProd n Y t` is the product of the `t i` in the symmetric algebra of
`F(Y)`. -/
theorem symPowIntVal_prod (n : ℕ) (Y : Cᵒᵖ) (t : Fin n → F.obj Y) :
    symPowIntVal (F.symmetricAlgebraProd n Y t) =
      ∏ i : Fin n, SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj Y) (F.obj Y) (t i) := rfl

/-- The product of no sections is the unit. -/
theorem symmetricAlgebraProd_zero (Y : Cᵒᵖ) (t : Fin 0 → F.obj Y) :
    F.symmetricAlgebraProd 0 Y t = (symPowIntOne F).eval Y :=
  symPowIntVal_injective (0 : ℤ) F (by
    rw [symPowIntVal_prod, PresheafOfModules.symPowIntVal_one]
    exact Fin.prod_univ_zero _)

/-- The product of `n + 1` sections is the product of the first `n` with the last. -/
theorem symmetricAlgebraProd_succ (n : ℕ) (Y : Cᵒᵖ) (t : Fin (n + 1) → F.obj Y) :
    F.symmetricAlgebraProd (n + 1) Y t =
      ((symPowIntGradedAlgebra F).mul (n : ℤ) 1).app Y
        (F.symmetricAlgebraProd n Y fun i ↦ t i.castSucc)
        (PresheafOfModules.Hom.app (symPowIntGen F) Y (t (Fin.last n))) :=
  symPowIntVal_injective ((n + 1 : ℕ) : ℤ) F (by
    simp only [symmetricAlgebraProd]
    exact Fin.prod_univ_castSucc _)

/-- The `n`-th symmetric power of `F(Y)` is spanned by the products of `n` elements. -/
theorem mem_span_range_symmetricAlgebraProd (n : ℕ) (Y : Cᵒᵖ)
    (x : (symPowInt (n : ℤ) F).obj Y) :
    x ∈ Submodule.span ((O ⋙ forget₂ _ RingCat).obj Y)
      (Set.range fun t : Fin n → F.obj Y ↦ F.symmetricAlgebraProd n Y t) := by
  have hpre : (SymPow.symmetricPowerInt (n : ℤ) ((O ⋙ forget₂ CommRingCat RingCat).obj Y)
          (F.obj Y)).subtype ⁻¹'
        (Set.range fun t : Fin n → F.obj Y ↦
          ∏ i : Fin n,
            SymmetricAlgebra.ι ((O ⋙ forget₂ CommRingCat RingCat).obj Y) (F.obj Y) (t i)) =
      Set.range fun t : Fin n → F.obj Y ↦ F.symmetricAlgebraProd n Y t := by
    ext y
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩, fun ⟨t, h⟩ ↦ ⟨t, congrArg Subtype.val h⟩⟩
  refine hpre ▸ Submodule.mem_span_preimage_subtype _ _ ?_ ?_ x
  · rintro - ⟨t, rfl⟩
    exact SymmetricAlgebra.prod_ι_mem _ t
  · intro y hy
    have h2 : y ∈ SymPow.symmetricPower n ((O ⋙ forget₂ CommRingCat RingCat).obj Y)
        (F.obj Y) := hy
    rw [SymmetricAlgebra.symmetricPower_eq_span_prod_ι] at h2
    exact h2

end PresheafOfModules

/-- Let `φ : M ⟶ N` be a morphism of presheaves of modules and `p` a submodule of `N(Y)`.  If `φ`
sends the elements of `S` into `p`, it sends the span of `S` into `p`. -/
theorem PresheafOfModules.mem_of_mem_span_of_forall {C : Type u} [Category.{v} C]
    {R₀ : Cᵒᵖ ⥤ RingCat.{w}} {M N : PresheafOfModules.{w} R₀} (φ : M ⟶ N) (Y : Cᵒᵖ)
    (p : Submodule (R₀.obj Y) (N.obj Y)) (S : Set (M.obj Y))
    (hS : ∀ y ∈ S, PresheafOfModules.Hom.app φ Y y ∈ p) {m : M.obj Y}
    (hm : m ∈ Submodule.span (R₀.obj Y) S) : PresheafOfModules.Hom.app φ Y m ∈ p :=
  (Submodule.span_le (p := p.comap (PresheafOfModules.Hom.app φ Y).hom)).2
    (fun y hy ↦ hS y hy) hm

namespace DCAG.RelativeProj

variable (X : Scheme.{u}) (F : X.Modules)
  (hqc : ∀ n : ℕ, ((SheafOfModules.sheafifiedSymmetricAlgebra
    (Opens.grothendieckTopology ↥X) F).piece (n : ℤ)).IsQuasicoherent)

/-- The map from the `d`-th symmetric power of `F(V)` to the sections of the piece of degree `d` of
`Sym(F)` over `V`. -/
noncomputable abbrev symmetricSituationUnit (d : ℤ) (V : X.Opens)
    (m : (symPowInt d F.val).obj (op V)) :
    Γ((symmetricSituation X F hqc).pieceModules d, V) :=
  PresheafOfModules.Hom.app
    (sheafifyUnit (𝟙 X.ringCatSheaf.obj) (symPowInt d F.val)) (op V) m

/-- The map `symmetricSituationUnit` sends a product of `n` sections to the product of their images.
-/
theorem symmetricSituationUnit_symmetricAlgebraProd (V : X.Opens) :
    ∀ (n : ℕ) (t : Fin n → F.val.obj (op V)),
      symmetricSituationUnit X F hqc (n : ℤ) V (F.val.symmetricAlgebraProd n (op V) t) =
        (symmetricSituation X F hqc).homogeneousPow V n fun i ↦
          symmetricSituationUnit X F hqc 1 V
            (PresheafOfModules.Hom.app (symPowIntGen F.val) (op V) (t i)) := by
  intro n
  induction n with
  | zero =>
      intro t
      exact (congrArg (symmetricSituationUnit X F hqc ((0 : ℕ) : ℤ) V)
          (F.val.symmetricAlgebraProd_zero (op V) t)).trans
        ((symPowIntGradedAlgebra F.val).sheafify_one_eval
          (𝟙 X.ringCatSheaf.obj) (op V)).symm
  | succ n ih =>
      intro t
      exact (congrArg (symmetricSituationUnit X F hqc ((n + 1 : ℕ) : ℤ) V)
          (F.val.symmetricAlgebraProd_succ n (op V) t)).trans
        (((symPowIntGradedAlgebra F.val).sheafify_mul_unit
            (𝟙 X.ringCatSheaf.obj) (n : ℤ) 1 (op V) _ _).symm.trans
          (congrArg
            (fun w ↦ (symmetricSituation X F hqc).pieceMul (n : ℤ) 1 V w
              (symmetricSituationUnit X F hqc 1 V
                (PresheafOfModules.Hom.app (symPowIntGen F.val) (op V)
                  (t (Fin.last n)))))
            (ih fun i ↦ t i.castSucc)))

/-- A submodule of the sections of `Symⁿ(F)` over `V` that contains the images of the products of
`n` sections of `F` contains the image of the `n`-th symmetric power of `F(V)`. -/
private theorem symmetricSituationUnit_mem_of_forall
    (V : (symmetricSituation X F hqc).base.Opens) (n : ℕ)
    (p : Submodule Γ((symmetricSituation X F hqc).base, V)
      Γ((symmetricSituation X F hqc).pieceModules (n : ℤ), V))
    (hp : ∀ t : Fin n → F.val.obj (op V),
      symmetricSituationUnit X F hqc (n : ℤ) V (F.val.symmetricAlgebraProd n (op V) t) ∈ p)
    (m : (symPowInt (n : ℤ) F.val).obj (op V)) :
    symmetricSituationUnit X F hqc (n : ℤ) V m ∈ p :=
  PresheafOfModules.mem_of_mem_span_of_forall
    (sheafifyUnit (𝟙 X.ringCatSheaf.obj) (symPowInt (n : ℤ) F.val)) (op V) p _
    (fun _ hy ↦ by
      obtain ⟨t, rfl⟩ := hy
      exact hp t)
    (F.val.mem_span_range_symmetricAlgebraProd n (op V) m)

/-- The image of the `n`-th symmetric power of `F(V)` lies in the span of the products of `n`
sections of degree one. -/
private theorem symmetricSituationUnit_mem_span_homogeneousPow
    (V : (symmetricSituation X F hqc).base.Opens) (n : ℕ)
    (m : (symPowInt (n : ℤ) F.val).obj (op V)) :
    symmetricSituationUnit X F hqc (n : ℤ) V m ∈
      Submodule.span Γ((symmetricSituation X F hqc).base, V)
        (Set.range fun z : Fin n → Γ((symmetricSituation X F hqc).pieceModules (1 : ℤ), V) ↦
          (symmetricSituation X F hqc).homogeneousPow V n z) :=
  symmetricSituationUnit_mem_of_forall X F hqc V n
    (Submodule.span Γ((symmetricSituation X F hqc).base, V)
      (Set.range fun z : Fin n → Γ((symmetricSituation X F hqc).pieceModules (1 : ℤ), V) ↦
        (symmetricSituation X F hqc).homogeneousPow V n z))
    (fun t ↦ Submodule.subset_span
      ⟨_, (symmetricSituationUnit_symmetricAlgebraProd X F hqc V n t).symm⟩) m

/-- The symmetric algebra of `F` is locally generated in degree one over every open. -/
theorem isLocallyDegreeOneGenerated_symmetricSituation
    (U : (symmetricSituation X F hqc).base.Opens) :
    (symmetricSituation X F hqc).IsLocallyDegreeOneGenerated U := by
  intro n a x hx
  obtain ⟨V, f, hf, hxV⟩ := DCAG.liftSieve_mem (𝟙 X.ringCatSheaf.obj)
    (symPowInt (n : ℤ) F.val) (X := op U) a x hx
  obtain ⟨m, hm⟩ := DCAG.exists_lift_of_liftSieve (𝟙 X.ringCatSheaf.obj)
    (symPowInt (n : ℤ) F.val) a f hf
  refine ⟨V, f.le, hxV, ?_⟩
  have hm' : (symmetricSituation X F hqc).pieceRestrict (n : ℤ) f.le a =
      symmetricSituationUnit X F hqc (n : ℤ) V m := hm.symm
  exact hm' ▸ symmetricSituationUnit_mem_span_homogeneousPow X F hqc V n m

/-- On an affine open, the graded ring of sections of `Sym(F)` is generated in degree one over its
degree-zero part. -/
theorem adjoin_sectionRingGrading_one_eq_top_symmetricSituation
    (U : (symmetricSituation X F hqc).base.Opens) (hU : IsAffineOpen U) :
    Algebra.adjoin ↥((symmetricSituation X F hqc).sectionRingGrading U 0)
      ((symmetricSituation X F hqc).sectionRingGrading U 1 :
        Set ((symmetricSituation X F hqc).sectionRing U)) = ⊤ :=
  (symmetricSituation X F hqc).adjoin_sectionRingGrading_one_eq_top U hU
    (isLocallyDegreeOneGenerated_symmetricSituation X F hqc U)

/-- On an affine open, the graded ring of sections of the symmetric algebra of a quasi-coherent
module is generated in degree one over its degree-zero part. -/
theorem adjoin_sectionRingGrading_one_eq_top_symmetricSituationOfQuasicoherent
    (E : X.Modules) [E.IsQuasicoherent]
    (U : (symmetricSituationOfQuasicoherent X E).base.Opens) (hU : IsAffineOpen U) :
    Algebra.adjoin ↥((symmetricSituationOfQuasicoherent X E).sectionRingGrading U 0)
      ((symmetricSituationOfQuasicoherent X E).sectionRingGrading U 1 :
        Set ((symmetricSituationOfQuasicoherent X E).sectionRing U)) = ⊤ :=
  adjoin_sectionRingGrading_one_eq_top_symmetricSituation X E _ U hU

end DCAG.RelativeProj
