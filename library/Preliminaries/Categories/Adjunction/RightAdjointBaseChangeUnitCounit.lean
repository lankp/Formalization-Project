/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/RightAdjointBaseChangeUnitCounit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.PushedForwardTwistedBaseChange

/-!
# The base change map of right adjoints and the counits

Let `Lf, Lf', Lg, Lg'` be the functors of a commutative square with right adjoints
`Rf, Rf', Rg, Rg'`, let `Rf ⊣ a` and `Rf' ⊣ a'`, and let the mate `ξ : a' ⋙ Rg' ⟶ Rg ⋙ a` be an
isomorphism. The base change maps `β : Rf ⋙ Lg ⟶ Lg' ⋙ Rf'` and `α : a ⋙ Lg' ⟶ Lg ⋙ a'` are
compatible with the counits: `Lg(Tr_K)` is the composite of `β_{a K}`, of `Rf'(α_K)` and of
`Tr'_{Lg K}`.

## Main results

* `DCAG.CategoryTheory.BaseChange.mateEquiv_symm_app_leftAdjointUniq`: the inverse mate for other
  choices of the left adjoints
* `DCAG.CategoryTheory.BaseChange.rightAdjointBaseChange_app_eq`: a formula for `α_K`
* `DCAG.CategoryTheory.BaseChange.map_counit_eq_twoSquare_comp_map_rightAdjointBaseChange`: the
  compatibility with the counits

## References

* [Stacks Project, Tag 0B6J](https://stacks.math.columbia.edu/tag/0B6J)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DCAG.CategoryTheory.BaseChange

/-- Let `x : R₁ ⋙ G ⟶ H ⋙ R₂`, and let `L₁, L₁'` be left adjoints of `R₁` and `L₂, L₂'` left
adjoints of `R₂`. The inverse mates of `x` for the two choices correspond to each other through the
isomorphisms `L₁ ≅ L₁'` and `L₂ ≅ L₂'`. -/
theorem mateEquiv_symm_app_leftAdjointUniq {C D E F : Type*} [Category C] [Category D]
    [Category E] [Category F] {G : C ⥤ E} {H : D ⥤ F} {L₁ L₁' : C ⥤ D} {R₁ : D ⥤ C}
    {L₂ L₂' : E ⥤ F} {R₂ : F ⥤ E} (adj₁ : L₁ ⊣ R₁) (adj₁' : L₁' ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adj₂' : L₂' ⊣ R₂) (x : TwoSquare R₁ H G R₂) (K : C) :
    ((mateEquiv adj₁' adj₂').symm x).app K =
      (Adjunction.leftAdjointUniq adj₂' adj₂).hom.app (G.obj K) ≫
        ((mateEquiv adj₁ adj₂).symm x).app K ≫
          H.map ((Adjunction.leftAdjointUniq adj₁ adj₁').hom.app K) := by
  have e : ∀ {L₁ : C ⥤ D} {L₂ : E ⥤ F} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (K : C),
      ((mateEquiv adj₁ adj₂).symm x).app K =
      L₂.map (G.map (adj₁.unit.app K)) ≫ L₂.map (x.app (L₁.obj K)) ≫
        adj₂.counit.app (H.obj (L₁.obj K)) := fun _ _ K ↦ by simp [mateEquiv]
  set u := Adjunction.leftAdjointUniq adj₁ adj₁'
  set u' := Adjunction.leftAdjointUniq adj₂' adj₂
  have n₁ : ∀ {P Q : E} (φ : P ⟶ Q), u'.hom.app P ≫ L₂.map φ = L₂'.map φ ≫ u'.hom.app Q :=
    fun φ ↦ (u'.hom.naturality φ).symm
  have n₂ : x.app (L₁.obj K) ≫ R₂.map (H.map (u.hom.app K)) =
      G.map (R₁.map (u.hom.app K)) ≫ x.app (L₁'.obj K) :=
    (x.naturality (u.hom.app K)).symm
  have n₃ : L₂'.map (R₂.map (H.map (u.hom.app K))) ≫ adj₂'.counit.app (H.obj (L₁'.obj K)) =
      adj₂'.counit.app (H.obj (L₁.obj K)) ≫ H.map (u.hom.app K) :=
    adj₂'.counit.naturality _
  have hu : adj₁.unit.app K ≫ R₁.map (u.hom.app K) = adj₁'.unit.app K :=
    Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₁' K
  have hc : u'.hom.app (R₂.obj (H.obj (L₁.obj K))) ≫ adj₂.counit.app (H.obj (L₁.obj K)) =
      adj₂'.counit.app (H.obj (L₁.obj K)) :=
    Adjunction.leftAdjointUniq_hom_app_counit adj₂' adj₂ _
  rw [e, e]
  simp only [Category.assoc]
  rw [reassoc_of% (n₁ _), reassoc_of% (n₁ _)]
  simp only [Functor.comp_obj]
  rw [reassoc_of% hc, ← n₃, ← L₂'.map_comp_assoc,
    ← L₂'.map_comp_assoc, ← L₂'.map_comp_assoc, Category.assoc, n₂, ← G.map_comp_assoc, hu]

variable {S : Type*} {T : Type*} {S' : Type*} {T' : Type*}
  [Category S] [Category T] [Category S'] [Category T']
  {Lf : S ⥤ T} {Rf : T ⥤ S} {Lf' : S' ⥤ T'} {Rf' : T' ⥤ S'}
  {Lg : S ⥤ S'} {Rg : S' ⥤ S} {Lg' : T ⥤ T'} {Rg' : T' ⥤ T} {Lc : S ⥤ T'}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (adjg : Lg ⊣ Rg) (adjg' : Lg' ⊣ Rg')
  (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
  {a : S ⥤ T} {a' : S' ⥤ T'} (adja : Rf ⊣ a) (adja' : Rf' ⊣ a')
  [IsIso (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja')]

omit [IsIso (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja')] in
/-- The conjugate identity of `ξ` and `β` on counits: `β` at `Rg'(a' N)` followed by the counit
of `Lg' ⋙ Rf' ⊣ a' ⋙ Rg'` is `Lg(Rf(ξ_N))` followed by the counit of `Rf ⋙ Lg ⊣ Rg ⋙ a`. -/
private lemma twoSquare_app_comp_counit_aux (N : S') :
    (twoSquare adjf adjf' eg ef).app (Rg'.obj (a'.obj N)) ≫
        Rf'.map (adjg'.counit.app (a'.obj N)) ≫ adja'.counit.app N =
      Lg.map (Rf.map
          ((rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja').app N)) ≫
        Lg.map (adja.counit.app (Rg.obj N)) ≫ adjg.counit.app N := by
  have h := conjugateEquiv_counit (adjg'.comp adja') (adja.comp adjg)
    (twoSquare adjf adjf' eg ef) N
  rw [← rightAdjointSquare_natTrans_eq] at h
  simpa only [Adjunction.comp_counit_app, Functor.comp_map, Functor.comp_obj] using h.symm

/-- The map `α_K` is the composite of `Lg'` of `a` of the unit of `Lg ⊣ Rg` at `K`, of `Lg'` of
`ξ⁻¹` at `Lg K` and of the counit of `Lg' ⊣ Rg'`. -/
theorem rightAdjointBaseChange_app_eq (K : S) :
    (rightAdjointBaseChange adjf adjf' adjg adjg' eg ef adja adja').app K =
      Lg'.map (a.map (adjg.unit.app K)) ≫
        Lg'.map ((inv (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja')).app
          (Lg.obj K)) ≫
        adjg'.counit.app (a'.obj (Lg.obj K)) := by
  set α := rightAdjointBaseChange adjf adjf' adjg adjg' eg ef adja adja'
  set ξ := rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja'
  have h₁ : Lg'.map ((inv ξ).app (Lg.obj K)) ≫ adjg'.counit.app (a'.obj (Lg.obj K)) =
      α.app (Rg.obj (Lg.obj K)) ≫ a'.map (adjg.counit.app (Lg.obj K)) :=
    mateEquiv_counit_symm adjg adjg' (TwoSquare.mk _ _ _ _ (inv ξ)) (Lg.obj K)
  have h₂ : Lg'.map (a.map (adjg.unit.app K)) ≫ α.app (Rg.obj (Lg.obj K)) =
      α.app K ≫ a'.map (Lg.map (adjg.unit.app K)) :=
    α.naturality (adjg.unit.app K)
  rw [h₁, reassoc_of% h₂, ← a'.map_comp, adjg.left_triangle_components, a'.map_id,
    Category.comp_id]

/-- `Lg` of the counit of `Rf ⊣ a` at `K` is the composite of `β` at `a K`, of `Rf'` of `α` at `K`
and of the counit of `Rf' ⊣ a'` at `Lg K`. -/
theorem map_counit_eq_twoSquare_comp_map_rightAdjointBaseChange (K : S) :
    Lg.map (adja.counit.app K) =
      (twoSquare adjf adjf' eg ef).app (a.obj K) ≫
        Rf'.map ((rightAdjointBaseChange adjf adjf' adjg adjg' eg ef adja adja').app K) ≫
          adja'.counit.app (Lg.obj K) := by
  set ξ := rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja'
  set β := twoSquare adjf adjf' eg ef
  set N := Lg.obj K
  rw [rightAdjointBaseChange_app_eq, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  have n₁ : Lg.map (Rf.map (a.map (adjg.unit.app K))) ≫ β.app (a.obj (Rg.obj N)) =
      β.app (a.obj K) ≫ Rf'.map (Lg'.map (a.map (adjg.unit.app K))) :=
    β.naturality _
  have n₂ : Lg.map (Rf.map ((inv ξ).app N)) ≫ β.app (Rg'.obj (a'.obj N)) =
      β.app (a.obj (Rg.obj N)) ≫ Rf'.map (Lg'.map ((inv ξ).app N)) :=
    β.naturality _
  have hinv : Lg.map (Rf.map ((inv ξ).app N)) ≫ Lg.map (Rf.map (ξ.app N)) =
      𝟙 _ := by
    rw [← Lg.map_comp, ← Rf.map_comp, ← NatTrans.comp_app, IsIso.inv_hom_id, NatTrans.id_app,
      Rf.map_id, Lg.map_id]
  have n₃ : Lg.map (Rf.map (a.map (adjg.unit.app K))) ≫ Lg.map (adja.counit.app (Rg.obj N)) =
      Lg.map (adja.counit.app K) ≫ Lg.map (adjg.unit.app K) := by
    rw [← Lg.map_comp, ← Lg.map_comp]
    exact congrArg Lg.map (adja.counit.naturality (adjg.unit.app K))
  rw [← reassoc_of% n₁, ← reassoc_of% n₂,
    twoSquare_app_comp_counit_aux adjf adjf' adjg adjg' eg ef adja adja' N, reassoc_of% hinv,
    reassoc_of% n₃, adjg.left_triangle_components, Category.comp_id]

end DCAG.CategoryTheory.BaseChange

end
