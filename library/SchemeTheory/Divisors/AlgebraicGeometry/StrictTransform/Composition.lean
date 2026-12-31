/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StrictTransform/Composition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Divisors.IsoOffCentre
public import SchemeTheory.Divisors.Iterated
public import SchemeTheory.Divisors.Quasicoherent

/-!
# Iterated strict transforms of a module

Let `f : X ⟶ S` be a morphism of schemes, let `b : S₁ ⟶ S` and `c : S₂ ⟶ S₁` be a composable pair
and let `d : T ⟶ S` be identified with `c ≫ b` as an `S`-scheme. Given ideal sheaves `E` on `S₁`,
`E'` on `S₂` and `E''` on `T`, the strict transform along `c` of the strict transform along `b` is
compared with the strict transform along `d`. Both are quotients of the pullback of `F`, and they
agree if the iterated strict transform has no nonzero local sections supported in the union of the
two exceptional preimages.

## Main results

* `DCAG.StrictTransform.preimage_exceptionalPreimage_union_blowUp`
* `DCAG.StrictTransform.exists_sheaf_iso_comp`
* `DCAG.StrictTransform.exists_baseChange_iso_sheaf_iso_comp`
* `DCAG.StrictTransform.exists_baseChange_iso_sheaf_iso_comp_blowUp`

## References

* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 080H](https://stacks.math.columbia.edu/tag/080H)
* [Stacks Project, Tag 080I](https://stacks.math.columbia.edu/tag/080I)
* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.StrictTransform

open AlgebraicGeometry.Scheme.Modules hiding pullback

variable {X S S₁ S₂ T : Scheme.{u}}

/-- For a blowup of `S` in `I` followed by a blowup of the blowup in `J`, the union of the inverse
image of the first exceptional preimage and the second exceptional preimage is the inverse image of
`Supp J ∪ Supp (exceptionalIdeal I)` under the structure morphism of the iterated base change
([Stacks, Tag 080H (2)]). -/
public lemma preimage_exceptionalPreimage_union_blowUp (f : X ⟶ S) (I : S.IdealSheafData)
    (J : (AlgebraicGeometry.blowUp I).IdealSheafData) :
    (pullback.fst (pullback.snd f (AlgebraicGeometry.blowUpToBase I))
          (AlgebraicGeometry.blowUpToBase J)).base ⁻¹'
        exceptionalPreimage f (AlgebraicGeometry.blowUpToBase I)
          (AlgebraicGeometry.exceptionalIdeal I) ∪
      exceptionalPreimage (pullback.snd f (AlgebraicGeometry.blowUpToBase I))
        (AlgebraicGeometry.blowUpToBase J) (AlgebraicGeometry.exceptionalIdeal J) =
    (pullback.snd (pullback.snd f (AlgebraicGeometry.blowUpToBase I))
          (AlgebraicGeometry.blowUpToBase J) ≫ AlgebraicGeometry.blowUpToBase J).base ⁻¹'
      (J.supportSet ∪ (AlgebraicGeometry.exceptionalIdeal I).supportSet) := by
  have hpre {A B C : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C) (Z : Set C) :
      (p ≫ q).base ⁻¹' Z = p.base ⁻¹' (q.base ⁻¹' Z) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]
  have h1 : exceptionalPreimage (pullback.snd f (AlgebraicGeometry.blowUpToBase I))
        (AlgebraicGeometry.blowUpToBase J) (AlgebraicGeometry.exceptionalIdeal J) =
      (pullback.snd (pullback.snd f (AlgebraicGeometry.blowUpToBase I))
          (AlgebraicGeometry.blowUpToBase J) ≫
        AlgebraicGeometry.blowUpToBase J).base ⁻¹' J.supportSet := by
    rw [hpre]
    exact congrArg (_ ⁻¹' ·) (supportSet_exceptionalIdeal J)
  have h2 : (pullback.fst (pullback.snd f (AlgebraicGeometry.blowUpToBase I))
          (AlgebraicGeometry.blowUpToBase J)).base ⁻¹'
        exceptionalPreimage f (AlgebraicGeometry.blowUpToBase I)
          (AlgebraicGeometry.exceptionalIdeal I) =
      (pullback.snd (pullback.snd f (AlgebraicGeometry.blowUpToBase I))
          (AlgebraicGeometry.blowUpToBase J) ≫ AlgebraicGeometry.blowUpToBase J).base ⁻¹'
        (AlgebraicGeometry.exceptionalIdeal I).supportSet := by
    rw [show exceptionalPreimage f (AlgebraicGeometry.blowUpToBase I)
          (AlgebraicGeometry.exceptionalIdeal I) =
        (pullback.snd f (AlgebraicGeometry.blowUpToBase I)).base ⁻¹'
          (AlgebraicGeometry.exceptionalIdeal I).supportSet from rfl, ← hpre,
      pullback.condition (f := pullback.snd f (AlgebraicGeometry.blowUpToBase I))
        (g := AlgebraicGeometry.blowUpToBase J)]
  rw [h1, h2, ← Set.preimage_union, Set.union_comm]

/-- Two epimorphisms out of a module which are isomorphisms over an open `W`, onto modules without
nonzero sections supported off `W`, differ by an isomorphism. -/
private lemma exists_iso_of_isIso_restrictFunctor_map (W : X.Opens) {A B C : X.Modules}
    (r : A ⟶ B) (q : A ⟶ C) [Epi r] [Epi q] (hr : IsIso ((restrictFunctor W.ι).map r))
    (hq : IsIso ((restrictFunctor W.ι).map q)) (hB : Mono ((restrictAdjunction W.ι).unit.app B))
    (hC : Mono ((restrictAdjunction W.ι).unit.app C)) : ∃ a : B ≅ C, r ≫ a.hom = q := by
  have hkey {A' : X.Modules} (a : A' ⟶ A) : a ≫ r = 0 ↔ a ≫ q = 0 :=
    (comp_eq_zero_iff_restrictFunctor_map_eq_zero W r a).trans
      (comp_eq_zero_iff_restrictFunctor_map_eq_zero W q a).symm
  exact ⟨DCAG.Abelian.isoOfEpiSameKernel r q hkey,
    DCAG.Abelian.isoOfEpiSameKernel_fac r q hkey⟩

/-- The quotient map from the pullback of `F` to the iterated strict transform is an isomorphism
over every open which misses both exceptional preimages. -/
private lemma isIso_restrictFunctor_map_comp_π (f : X ⟶ S) (b : S₁ ⟶ S) (c : S₂ ⟶ S₁)
    (E : S₁.IdealSheafData) (E' : S₂.IdealSheafData) (F : X.Modules)
    {A : (baseChange (pullback.snd f b) c).Modules}
    (t : A ≅ (Scheme.Modules.pullback (pullback.fst (pullback.snd f b) c)).obj
      ((Scheme.Modules.pullback (pullback.fst f b)).obj F))
    (W : (baseChange (pullback.snd f b) c).Opens)
    (hWI : W ≤ pullback.fst (pullback.snd f b) c ⁻¹ᵁ exceptionalComplement f b E)
    (hWJ : W ≤ exceptionalComplement (pullback.snd f b) c E') :
    IsIso ((restrictFunctor W.ι).map (t.hom ≫
      (Scheme.Modules.pullback (pullback.fst (pullback.snd f b) c)).map (π f b E F) ≫
        π (pullback.snd f b) c E' (sheaf f b E F))) := by
  have := isIso_restrictFunctor_map_π f b E F
  have := isIso_restrictFunctor_map_π (pullback.snd f b) c E' (sheaf f b E F)
  have := isIso_restrictFunctor_map_pullback_map (pullback.fst (pullback.snd f b) c)
    (exceptionalComplement f b E) (π f b E F)
  have := isIso_restrictFunctor_map_of_le hWI
    ((Scheme.Modules.pullback (pullback.fst (pullback.snd f b) c)).map (π f b E F))
  have := isIso_restrictFunctor_map_of_le hWJ (π (pullback.snd f b) c E' (sheaf f b E F))
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Under the identification of the base change of `f` along `b` and then along `c` with its base
change along `d`, the strict transform along `c` of the strict transform along `b` of a module is
its strict transform along `d`, compatibly with the quotient maps. -/
public lemma exists_sheaf_iso_comp (f : X ⟶ S) (b : S₁ ⟶ S) (c : S₂ ⟶ S₁) (d : T ⟶ S)
    (e : Over.mk (c ≫ b) ≅ Over.mk d) (E : S₁.IdealSheafData) (E' : S₂.IdealSheafData)
    (E'' : T.IdealSheafData) (F : X.Modules)
    (hZ : (DCAG.IteratedBaseChange.iso f b c d e).hom.base ⁻¹' exceptionalPreimage f d E'' =
      (pullback.fst (pullback.snd f b) c).base ⁻¹' exceptionalPreimage f b E ∪
        exceptionalPreimage (pullback.snd f b) c E')
    (hQJ : ∀ (U : (baseChange (pullback.snd f b) c).Opens)
        (s : Γ(sheaf (pullback.snd f b) c E' (sheaf f b E F), U)),
        s ∈ (supportedSectionsSubmodule
          ((pullback.fst (pullback.snd f b) c).base ⁻¹' exceptionalPreimage f b E ∪
            exceptionalPreimage (pullback.snd f b) c E')
          (sheaf (pullback.snd f b) c E' (sheaf f b E F))).toSubmodule.obj (op U) → s = 0) :
    ∃ s : (Scheme.Modules.pullback (DCAG.IteratedBaseChange.iso f b c d e).hom).obj
        (sheaf f d E'' F) ≅ sheaf (pullback.snd f b) c E' (sheaf f b E F),
      (Scheme.Modules.pullback (DCAG.IteratedBaseChange.iso f b c d e).hom).map
          (π f d E'' F) ≫ s.hom =
        (((Scheme.Modules.pullbackComp (DCAG.IteratedBaseChange.iso f b c d e).hom
              (pullback.fst f d)).app F) ≪≫
          ((Scheme.Modules.pullbackCongr
              (DCAG.IteratedBaseChange.iso_hom_fst f b c d e)).app F) ≪≫
          ((Scheme.Modules.pullbackComp (pullback.fst (pullback.snd f b) c)
              (pullback.fst f b)).symm.app F)).hom ≫
          (Scheme.Modules.pullback (pullback.fst (pullback.snd f b) c)).map
            (π f b E F) ≫ π (pullback.snd f b) c E' (sheaf f b E F) := by
  let g := (DCAG.IteratedBaseChange.iso f b c d e).hom
  let W := g ⁻¹ᵁ exceptionalComplement f d E''
  have hWc : (W : Set (baseChange (pullback.snd f b) c))ᶜ =
      g.base ⁻¹' exceptionalPreimage f d E'' := by
    ext x
    simp [W, exceptionalPreimage]
  have hW {x} (hx : x ∈ W) : x ∉ g.base ⁻¹' exceptionalPreimage f d E'' := fun h => hWc.ge h hx
  have := isIso_restrictFunctor_map_π f d E'' F
  exact exists_iso_of_isIso_restrictFunctor_map W _ _
    (isIso_restrictFunctor_map_pullback_map g (exceptionalComplement f d E'') (π f d E'' F))
    (isIso_restrictFunctor_map_comp_π f b c E E' F _ W (fun x hx h => hW hx (hZ ▸ Or.inl h))
      fun x hx h => hW hx (hZ ▸ Or.inr h))
    (mono_unit_app_of_supportedSections_eq_zero W _ (hWc ▸ supportedSections_eq_zero_of_pullback
      g (exceptionalPreimage f d E'') _ (supportedSections_sheaf_eq_zero f d E'' F)))
    (mono_unit_app_of_supportedSections_eq_zero W _ (hWc ▸ hZ ▸ hQJ))

/-- There are an isomorphism `g` of the iterated base change with the base change along `d`,
compatible with both projections, and an isomorphism along `g` of the iterated strict transform of a
module with its strict transform along `d`, compatible with the quotient maps ([Stacks, Tag 080I
(1)]). -/
public lemma exists_baseChange_iso_sheaf_iso_comp (f : X ⟶ S) (b : S₁ ⟶ S) (c : S₂ ⟶ S₁)
    (d : T ⟶ S) (e : Over.mk (c ≫ b) ≅ Over.mk d) (E : S₁.IdealSheafData)
    (E' : S₂.IdealSheafData) (E'' : T.IdealSheafData) (F : X.Modules)
    (hZ : (DCAG.IteratedBaseChange.iso f b c d e).hom.base ⁻¹' exceptionalPreimage f d E'' =
      (pullback.fst (pullback.snd f b) c).base ⁻¹' exceptionalPreimage f b E ∪
        exceptionalPreimage (pullback.snd f b) c E')
    (hQJ : ∀ (U : (baseChange (pullback.snd f b) c).Opens)
        (s : Γ(sheaf (pullback.snd f b) c E' (sheaf f b E F), U)),
        s ∈ (supportedSectionsSubmodule
          ((pullback.fst (pullback.snd f b) c).base ⁻¹' exceptionalPreimage f b E ∪
            exceptionalPreimage (pullback.snd f b) c E')
          (sheaf (pullback.snd f b) c E' (sheaf f b E F))).toSubmodule.obj (op U) → s = 0) :
    let f₁ : baseChange f b ⟶ S₁ := pullback.snd f b
    let pK := pullback.fst f d
    let pI := pullback.fst f b
    let pJ := pullback.fst f₁ c
    let FK := (Scheme.Modules.pullback pK).obj F
    let FI := (Scheme.Modules.pullback pI).obj F
    let QK := sheaf f d E'' F
    let QI := sheaf f b E F
    let QJ := sheaf f₁ c E' QI
    ∃ (g : baseChange f₁ c ≅ baseChange f d) (hg : g.hom ≫ pK = pJ ≫ pI),
      (g.hom ≫ pullback.snd f d = pullback.snd f₁ c ≫ e.hom.left) ∧
      ∃ s : (Scheme.Modules.pullback g.hom).obj QK ≅ QJ,
        let t : (Scheme.Modules.pullback g.hom).obj FK ≅ (Scheme.Modules.pullback pJ).obj FI :=
          ((Scheme.Modules.pullbackComp g.hom pK).app F) ≪≫
            ((Scheme.Modules.pullbackCongr hg).app F) ≪≫
            ((Scheme.Modules.pullbackComp pJ pI).symm.app F)
        let qK : FK ⟶ QK := π f d E'' F
        let qI : FI ⟶ QI := π f b E F
        let qJ : (Scheme.Modules.pullback pJ).obj QI ⟶ QJ := π f₁ c E' QI
        (Scheme.Modules.pullback g.hom).map qK ≫ s.hom =
          t.hom ≫ (Scheme.Modules.pullback pJ).map qI ≫ qJ :=
  ⟨DCAG.IteratedBaseChange.iso f b c d e,
    DCAG.IteratedBaseChange.iso_hom_fst f b c d e,
    DCAG.IteratedBaseChange.iso_hom_snd f b c d e,
    exists_sheaf_iso_comp f b c d e E E' E'' F hZ hQJ⟩

/-- For `b` the blowup of `S` in `I`, `c` the blowup of the blowup in `J`, and `d` the blowup of `S`
in a third centre `K` whose support is `Supp I ∪ b(Supp J)`, the iterated strict transform of `F`
agrees with the strict transform in the composite centre, compatibly with both projections and with
the quotient maps ([Stacks, Tag 080I (1)]). -/
public lemma exists_baseChange_iso_sheaf_iso_comp_blowUp (f : X ⟶ S) (I K : S.IdealSheafData)
    (J : (AlgebraicGeometry.blowUp I).IdealSheafData)
    (hK : K.supportSet = I.supportSet ∪
      (AlgebraicGeometry.blowUpToBase I).base '' J.supportSet)
    (e : Over.mk (AlgebraicGeometry.blowUpToBase J ≫ AlgebraicGeometry.blowUpToBase I) ≅
      Over.mk (AlgebraicGeometry.blowUpToBase K))
    (F : X.Modules)
    (hQJ : ∀ (U : (baseChange (pullback.snd f (AlgebraicGeometry.blowUpToBase I))
          (AlgebraicGeometry.blowUpToBase J)).Opens)
        (s : Γ(sheaf (pullback.snd f (AlgebraicGeometry.blowUpToBase I))
          (AlgebraicGeometry.blowUpToBase J) (AlgebraicGeometry.exceptionalIdeal J)
          (sheaf f (AlgebraicGeometry.blowUpToBase I)
            (AlgebraicGeometry.exceptionalIdeal I) F), U)),
        s ∈ (supportedSectionsSubmodule
            ((pullback.snd (pullback.snd f (AlgebraicGeometry.blowUpToBase I))
              (AlgebraicGeometry.blowUpToBase J) ≫
                AlgebraicGeometry.blowUpToBase J).base ⁻¹'
              (J.supportSet ∪ (AlgebraicGeometry.exceptionalIdeal I).supportSet))
            (sheaf (pullback.snd f (AlgebraicGeometry.blowUpToBase I))
              (AlgebraicGeometry.blowUpToBase J) (AlgebraicGeometry.exceptionalIdeal J)
              (sheaf f (AlgebraicGeometry.blowUpToBase I)
                (AlgebraicGeometry.exceptionalIdeal I) F))).toSubmodule.obj (op U) → s = 0) :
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
  exists_baseChange_iso_sheaf_iso_comp f (AlgebraicGeometry.blowUpToBase I)
    (AlgebraicGeometry.blowUpToBase J) (AlgebraicGeometry.blowUpToBase K) e
    (AlgebraicGeometry.exceptionalIdeal I) (AlgebraicGeometry.exceptionalIdeal J)
    (AlgebraicGeometry.exceptionalIdeal K) F
    (iso_preimage_exceptionalPreimage_blowUp f I K J hK e)
    (by rw [preimage_exceptionalPreimage_union_blowUp f I J]; exact hQJ)

end DCAG.StrictTransform

end
