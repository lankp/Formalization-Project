/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StrictTransform/CompositionBlowUp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.AlgebraicGeometry.StrictTransform.Composition
public import SchemeTheory.Divisors.DifferentCentres

/-!
# Iterated strict transforms of a module on the base change

Let `f : X ⟶ S` be a morphism of schemes and `F` a module on `X`. Let `b` be the blowup of `S` in
`I`, `c` the blowup of the result in `J`, and `K` a center on `S` whose blowup is the composite of
`b` and `c` and whose support is `Supp I ∪ b (Supp J)`. The strict transform along `c` of the strict
transform of `F` along `b` is the strict transform of `F` along the blowup in `K`.

## Main results

* `DCAG.StrictTransform.supportedSections_sheaf_blowUp_union_eq_zero`
* `DCAG.StrictTransform.strictTransformSheaf_comp_blowUp`

## References

* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 080H](https://stacks.math.columbia.edu/tag/080H)
* [Stacks Project, Tag 080I](https://stacks.math.columbia.edu/tag/080I)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.StrictTransform

open AlgebraicGeometry.Scheme.Modules hiding pullback

variable {X S : Scheme.{u}}

/-- Let `F` have no nonzero section with support in a subset `Z`. Over an open that does not meet
the inverse image of the exceptional divisor, the strict transform of `F` has no nonzero section
with support in the inverse image of `Z`. -/
private lemma supportedSections_sheaf_blowUp_eq_zero_of_le (f : X ⟶ S) (J : S.IdealSheafData)
    (F : X.Modules) (Z : Set X)
    (hF : ∀ (V : X.Opens) (t : Γ(F, V)),
      t ∈ (supportedSectionsSubmodule Z F).toSubmodule.obj (op V) → t = 0)
    {V : (baseChange f (AlgebraicGeometry.blowUpToBase J)).Opens}
    (hV : V ≤ exceptionalComplement f (AlgebraicGeometry.blowUpToBase J)
      (AlgebraicGeometry.exceptionalIdeal J))
    (t : Γ(sheaf f (AlgebraicGeometry.blowUpToBase J) (AlgebraicGeometry.exceptionalIdeal J) F, V))
    (ht : t ∈ (supportedSectionsSubmodule
        ((pullback.fst f (AlgebraicGeometry.blowUpToBase J)).base ⁻¹' Z)
        (sheaf f (AlgebraicGeometry.blowUpToBase J)
          (AlgebraicGeometry.exceptionalIdeal J) F)).toSubmodule.obj (op V)) : t = 0 := by
  have h₁ : IsOpenImmersion ((exceptionalComplement f (AlgebraicGeometry.blowUpToBase J)
      (AlgebraicGeometry.exceptionalIdeal J)).ι ≫
        pullback.fst f (AlgebraicGeometry.blowUpToBase J)) :=
    isOpenImmersion_exceptionalComplement_ι_comp_fst f J
  have h₂ : IsOpenImmersion (V.ι ≫ pullback.fst f (AlgebraicGeometry.blowUpToBase J)) := by
    rw [← Scheme.homOfLE_ι _ hV, Category.assoc]
    exact IsOpenImmersion.comp _ _
  let q := π f (AlgebraicGeometry.blowUpToBase J) (AlgebraicGeometry.exceptionalIdeal J) F
  have h₃ : IsIso ((restrictFunctor (exceptionalComplement f (AlgebraicGeometry.blowUpToBase J)
      (AlgebraicGeometry.exceptionalIdeal J)).ι).map q) :=
    isIso_restrictFunctor_map_π f (AlgebraicGeometry.blowUpToBase J)
      (AlgebraicGeometry.exceptionalIdeal J) F
  have h₄ : IsIso ((restrictFunctor V.ι).map q) := isIso_restrictFunctor_map_of_le hV _
  exact supportedSections_eq_zero_of_restrict_open _ _ V (supportedSections_eq_zero_of_mono _
    (asIso ((restrictFunctor V.ι).map q)).inv inferInstance
      (supportedSections_restrict_pullback_eq_zero
        (pullback.fst f (AlgebraicGeometry.blowUpToBase J)) Z F hF V)) t ht

/-- If `F` has no nonzero section with support over `Supp D`, then its strict transform along the
blowup in `J` has none with support over `Supp J ∪ Supp D`. -/
theorem supportedSections_sheaf_blowUp_union_eq_zero (f : X ⟶ S)
    (J D : S.IdealSheafData) (F : X.Modules)
    (hF : ∀ (V : X.Opens) (t : Γ(F, V)),
      t ∈ (supportedSectionsSubmodule (f.base ⁻¹' D.supportSet) F).toSubmodule.obj (op V) →
        t = 0)
    (U : (baseChange f (AlgebraicGeometry.blowUpToBase J)).Opens)
    (s : Γ(sheaf f (AlgebraicGeometry.blowUpToBase J)
      (AlgebraicGeometry.exceptionalIdeal J) F, U))
    (hs : s ∈ (supportedSectionsSubmodule
        ((pullback.snd f (AlgebraicGeometry.blowUpToBase J) ≫
          AlgebraicGeometry.blowUpToBase J).base ⁻¹' (J.supportSet ∪ D.supportSet))
        (sheaf f (AlgebraicGeometry.blowUpToBase J)
          (AlgebraicGeometry.exceptionalIdeal J) F)).toSubmodule.obj (op U)) : s = 0 := by
  have hJ : exceptionalPreimage f (AlgebraicGeometry.blowUpToBase J)
        (AlgebraicGeometry.exceptionalIdeal J) =
      (pullback.snd f (AlgebraicGeometry.blowUpToBase J) ≫
        AlgebraicGeometry.blowUpToBase J).base ⁻¹' J.supportSet :=
    congrArg (fun s ↦ (pullback.snd f (AlgebraicGeometry.blowUpToBase J)).base ⁻¹' s)
      (supportSet_exceptionalIdeal J)
  have hD : (pullback.fst f (AlgebraicGeometry.blowUpToBase J)).base ⁻¹'
        (f.base ⁻¹' D.supportSet) =
      (pullback.snd f (AlgebraicGeometry.blowUpToBase J) ≫
        AlgebraicGeometry.blowUpToBase J).base ⁻¹' D.supportSet :=
    congrArg (fun k : baseChange f (AlgebraicGeometry.blowUpToBase J) ⟶ S ↦
      k.base ⁻¹' D.supportSet) pullback.condition
  have hclosed : IsClosed (exceptionalPreimage f (AlgebraicGeometry.blowUpToBase J)
      (AlgebraicGeometry.exceptionalIdeal J)) :=
    (AlgebraicGeometry.exceptionalIdeal J).support.isClosed.preimage (by fun_prop)
  rw [Set.preimage_union, ← hJ, ← hD, supportedSectionsSubmodule_union_eq _ _ hclosed _
    fun V hV ↦ supportedSections_sheaf_blowUp_eq_zero_of_le f J F _ hF fun x hx hxZ ↦
      Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hV) hx hxZ] at hs
  exact supportedSections_sheaf_eq_zero f (AlgebraicGeometry.blowUpToBase J)
    (AlgebraicGeometry.exceptionalIdeal J) F U s hs

/-- The strict transform along the blowup in `J` of the strict transform of `F` along that in `I` is
its strict transform along the blowup in `K`, compatibly with the projections and the quotient maps.
-/
@[stacks 080I "part (1): strict transform of a module"]
theorem strictTransformSheaf_comp_blowUp (f : X ⟶ S) (I K : S.IdealSheafData)
    (J : (AlgebraicGeometry.blowUp I).IdealSheafData)
    (hK : K.supportSet = I.supportSet ∪
      (AlgebraicGeometry.blowUpToBase I).base '' J.supportSet)
    (e : Over.mk (AlgebraicGeometry.blowUpToBase J ≫ AlgebraicGeometry.blowUpToBase I) ≅
      Over.mk (AlgebraicGeometry.blowUpToBase K))
    (F : X.Modules) :
    let b := AlgebraicGeometry.blowUpToBase I
    let f₁ : baseChange f b ⟶ AlgebraicGeometry.blowUp I := pullback.snd f b
    let c := AlgebraicGeometry.blowUpToBase J
    let d := AlgebraicGeometry.blowUpToBase K
    let pK := pullback.fst f d
    let pI := pullback.fst f b
    let pJ := pullback.fst f₁ c
    let FK := (Scheme.Modules.pullback pK).obj F
    let FI := (Scheme.Modules.pullback pI).obj F
    let QK := sheaf f d (AlgebraicGeometry.exceptionalIdeal K) F
    let QI := sheaf f b (AlgebraicGeometry.exceptionalIdeal I) F
    let QJ := sheaf f₁ c (AlgebraicGeometry.exceptionalIdeal J) QI
    ∃ (g : baseChange f₁ c ≅ baseChange f d) (hg : g.hom ≫ pK = pJ ≫ pI),
      (g.hom ≫ pullback.snd f d = pullback.snd f₁ c ≫ e.hom.left) ∧
      ∃ s : (Scheme.Modules.pullback g.hom).obj QK ≅ QJ,
        let t : (Scheme.Modules.pullback g.hom).obj FK ≅ (Scheme.Modules.pullback pJ).obj FI :=
          ((Scheme.Modules.pullbackComp g.hom pK).app F) ≪≫
            ((Scheme.Modules.pullbackCongr hg).app F) ≪≫
            ((Scheme.Modules.pullbackComp pJ pI).symm.app F)
        let qK : FK ⟶ QK := π f d (AlgebraicGeometry.exceptionalIdeal K) F
        let qI : FI ⟶ QI := π f b (AlgebraicGeometry.exceptionalIdeal I) F
        let qJ : (Scheme.Modules.pullback pJ).obj QI ⟶ QJ :=
          π f₁ c (AlgebraicGeometry.exceptionalIdeal J) QI
        (Scheme.Modules.pullback g.hom).map qK ≫ s.hom =
          t.hom ≫ (Scheme.Modules.pullback pJ).map qI ≫ qJ :=
  exists_baseChange_iso_sheaf_iso_comp_blowUp f I K J hK e F
    (supportedSections_sheaf_blowUp_union_eq_zero
      (pullback.snd f (AlgebraicGeometry.blowUpToBase I)) J
      (AlgebraicGeometry.exceptionalIdeal I)
      (sheaf f (AlgebraicGeometry.blowUpToBase I)
        (AlgebraicGeometry.exceptionalIdeal I) F)
      (supportedSections_sheaf_eq_zero f (AlgebraicGeometry.blowUpToBase I)
        (AlgebraicGeometry.exceptionalIdeal I) F))

end DCAG.StrictTransform

end
