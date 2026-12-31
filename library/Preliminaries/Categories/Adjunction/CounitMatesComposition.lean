/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/CounitMatesComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Mathlib.Algebra.Homology.Additive
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology

/-!
# Composing mates of adjunctions, in terms of the counits

Let `fp ⊣ fs`, `gp ⊣ gs`, `cp ⊣ cs` and `hp ⊣ hs` be adjunctions. If `pm : cp ≅ gp ⋙ fp` is the mate
of `pc : cs ≅ fs ⋙ gs` and `T : cp ≅ hp` the mate of `tp : cs ≅ hs`, then `pm⁻¹ ≪≫ T` is the mate of
`pc⁻¹ ≪≫ tp`. -/

@[expose] public section

namespace CategoryTheory.Adjunction

section Mates

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- The isomorphism of left adjoints given by an isomorphism `tp` of right adjoints is the mate of
`tp`, in terms of the counits. -/
theorem leftAdjointUniq_ofNatIsoRight_hom_app_comp_counit {F F' : D ⥤ C} {G G' : C ⥤ D}
    (adj₁ : F ⊣ G) (adj₂ : F' ⊣ G') (tp : G ≅ G') (A : C) :
    F.map (tp.inv.app A) ≫ adj₁.counit.app A =
      (adj₁.leftAdjointUniq (adj₂.ofNatIsoRight tp.symm)).hom.app (G'.obj A) ≫
        adj₂.counit.app A := by
  have h := Adjunction.leftAdjointUniq_hom_app_counit adj₁ (adj₂.ofNatIsoRight tp.symm) A
  have hn := (adj₁.leftAdjointUniq (adj₂.ofNatIsoRight tp.symm)).hom.naturality (tp.inv.app A)
  simp only [Adjunction.ofNatIsoRight_counit, NatTrans.comp_app, Functor.whiskerRight_app,
    Iso.symm_inv] at h
  rw [← h, ← Category.assoc, hn, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- If `pm` is the mate of `pc` and `T` the mate of `tp`, then `pm⁻¹ ≪≫ T` is the mate of
`c = pc⁻¹ ≪≫ tp`, in terms of the counits. -/
theorem counit_mates_trans {fs : C ⥤ D} {gs : D ⥤ E} {cs hs : C ⥤ E} {fp : D ⥤ C}
    {gp : E ⥤ D} {cp hp : E ⥤ C} (af : fp ⊣ fs) (ag : gp ⊣ gs) (ac : cp ⊣ cs) (ah : hp ⊣ hs)
    (pc : cs ≅ fs ⋙ gs) (pm : cp ≅ gp ⋙ fp) (tp : cs ≅ hs) (T : cp ≅ hp)
    (c : fs ⋙ gs ≅ hs) (hc : c = pc.symm ≪≫ tp)
    (k : ∀ A, fp.map (gp.map (pc.hom.app A) ≫ ag.counit.app (fs.obj A)) ≫ af.counit.app A =
      pm.inv.app (cs.obj A) ≫ ac.counit.app A)
    (ht : ∀ A, cp.map (tp.inv.app A) ≫ ac.counit.app A = T.hom.app (hs.obj A) ≫ ah.counit.app A)
    (A : C) :
    fp.map (gp.map (c.inv.app A) ≫ ag.counit.app (fs.obj A)) ≫ af.counit.app A =
      pm.inv.app (hs.obj A) ≫ T.hom.app (hs.obj A) ≫ ah.counit.app A := by
  subst hc
  have kA := k A
  have hn := pm.inv.naturality (tp.inv.app A)
  simp only [Functor.comp_map] at hn
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at kA
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, CategoryTheory.Functor.map_comp,
    Category.assoc]
  rw [kA, reassoc_of% hn, ht]

/-- The identity `conjugateEquiv (ag.comp af) ac pm.hom = pc.inv` in terms of the counits. -/
theorem counit_comp_of_conjugateEquiv {fs : C ⥤ D} {gs : D ⥤ E} {cs : C ⥤ E} {fp : D ⥤ C}
    {gp : E ⥤ D} {cp : E ⥤ C} (af : fp ⊣ fs) (ag : gp ⊣ gs) (ac : cp ⊣ cs) (pm : cp ≅ gp ⋙ fp)
    (pc : cs ≅ fs ⋙ gs) (h : conjugateEquiv (ag.comp af) ac pm.hom = pc.inv) (A : C) :
    fp.map (gp.map (pc.hom.app A) ≫ ag.counit.app (fs.obj A)) ≫ af.counit.app A =
      pm.inv.app (cs.obj A) ≫ ac.counit.app A := by
  have he : conjugateIsoEquiv (ag.comp af) ac pm = pc.symm := Iso.ext h
  have h1 : (conjugateEquiv ac (ag.comp af)).symm pc.hom = pm.inv :=
    (Equiv.symm_apply_eq _).2 (congrArg Iso.inv he).symm
  have h2 := conjugateEquiv_counit_symm ac (ag.comp af) pc.hom A
  rw [h1] at h2
  simpa [Adjunction.comp_counit_app] using h2

/-- If `pm` is the isomorphism `leftAdjointUniq (ac.ofNatIsoRight pc) (ag.comp af)`, it is the mate
of `pc`. -/
theorem counit_comp_of_eq_leftAdjointUniq {fs : C ⥤ D} {gs : D ⥤ E} {cs : C ⥤ E} {fp : D ⥤ C}
    {gp : E ⥤ D} {cp : E ⥤ C} (af : fp ⊣ fs) (ag : gp ⊣ gs) (ac : cp ⊣ cs) (pm : cp ≅ gp ⋙ fp)
    (pc : cs ≅ fs ⋙ gs) (hpm : pm = (ac.ofNatIsoRight pc).leftAdjointUniq (ag.comp af))
    (A : C) :
    fp.map (gp.map (pc.hom.app A) ≫ ag.counit.app (fs.obj A)) ≫ af.counit.app A =
      pm.inv.app (cs.obj A) ≫ ac.counit.app A := by
  subst hpm
  exact counit_comp_of_conjugateEquiv af ag ac _ pc
    (DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom ac pc (ag.comp af)) A

/-- `leftAdjointUniq_ofNatIsoRight_hom_app_comp_counit` for an isomorphism `T` equal to that of the
uniqueness. -/
theorem counit_comp_of_eq_leftAdjointUniq_ofNatIsoRight {F F' : D ⥤ C} {G G' : C ⥤ D}
    (adj₁ : F ⊣ G) (adj₂ : F' ⊣ G') (tp : G ≅ G') (T : F ≅ F')
    (hT : T = adj₁.leftAdjointUniq (adj₂.ofNatIsoRight tp.symm)) (A : C) :
    F.map (tp.inv.app A) ≫ adj₁.counit.app A = T.hom.app (G'.obj A) ≫ adj₂.counit.app A := by
  subst hT
  exact leftAdjointUniq_ofNatIsoRight_hom_app_comp_counit adj₁ adj₂ tp A

end Mates

section Complexes

variable {V W U : Type*} [Category* V] [Preadditive V] [Category* W] [Preadditive W]
  [Category* U] [Preadditive U]

/-- `counit_mates_trans` on cochain complexes, degreewise. -/
theorem mapHomologicalComplex_counit_mates {fs : V ⥤ W} {gs : W ⥤ U} {cs hs : V ⥤ U}
    {fp : W ⥤ V} {gp : U ⥤ W} {cp hp : U ⥤ V} [hfs : fs.Additive] [hgs : gs.Additive]
    [hhs : hs.Additive] [hfp : fp.Additive] [hgp : gp.Additive] [hhp : hp.Additive]
    (af : fp ⊣ fs) (ag : gp ⊣ gs) (ac : cp ⊣ cs) (ah : hp ⊣ hs)
    (pc : cs ≅ fs ⋙ gs) (pm : cp ≅ gp ⋙ fp) (tp : cs ≅ hs) (T : cp ≅ hp)
    (c : fs ⋙ gs ≅ hs) (hc : c = pc.symm ≪≫ tp)
    (k : ∀ A, fp.map (gp.map (pc.hom.app A) ≫ ag.counit.app (fs.obj A)) ≫ af.counit.app A =
      pm.inv.app (cs.obj A) ≫ ac.counit.app A)
    (ht : ∀ A, cp.map (tp.inv.app A) ≫ ac.counit.app A = T.hom.app (hs.obj A) ≫ ah.counit.app A)
    (K : CochainComplex V ℤ) :
    (fp.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((gp.mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((Functor.mapHomologicalComplexCompIso c (ComplexShape.up ℤ)).inv.app K) ≫
          (NatTrans.mapHomologicalComplex ag.counit (ComplexShape.up ℤ)).app
            ((fs.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≫
        (NatTrans.mapHomologicalComplex af.counit (ComplexShape.up ℤ)).app K =
      (Functor.mapHomologicalComplexCompIso (pm.symm ≪≫ T) (ComplexShape.up ℤ)).hom.app
          ((hs.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        (NatTrans.mapHomologicalComplex ah.counit (ComplexShape.up ℤ)).app K := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  have h := counit_mates_trans af ag ac ah pc pm tp T c hc k ht (K.X n)
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    NatTrans.mapHomologicalComplex_app_f, Functor.mapHomologicalComplexCompIso_inv_app_f,
    Functor.mapHomologicalComplexCompIso_hom_app_f, Iso.symm_hom, Iso.trans_hom,
    NatTrans.comp_app, Category.assoc] at h ⊢
  exact h

end Complexes

section Homotopy

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- `counit_mates_trans` on homotopy categories. The adjunctions and the isomorphism of the homotopy
categories are given with equations to those that the degreewise data induce. -/
theorem mapHomotopyCategory_counit_mates_of_eq {V : Type u₁} {W : Type u₂} {U : Type u₃}
    {cV : Category.{v₁} V} {cW : Category.{v₂} W} {cU : Category.{v₃} U}
    {pV : Preadditive V} {pW : Preadditive W} {pU : Preadditive U}
    {fs : V ⥤ W} {gs : W ⥤ U} {cs hs : V ⥤ U} {fp : W ⥤ V} {gp : U ⥤ W} {cp hp : U ⥤ V}
    {hfs : fs.Additive} {hgs : gs.Additive} {hhs : hs.Additive} {hfp : fp.Additive}
    {hgp : gp.Additive} {hcp : cp.Additive} {hhp : hp.Additive}
    {af : fp ⊣ fs} {ag : gp ⊣ gs} {ac : cp ⊣ cs} {ah : hp ⊣ hs}
    {pc : cs ≅ fs ⋙ gs} {pm : cp ≅ gp ⋙ fp} {tp : cs ≅ hs} {T : cp ≅ hp}
    {c : fs ⋙ gs ≅ hs} (hc : c = pc.symm ≪≫ tp)
    (k : ∀ A, fp.map (gp.map (pc.hom.app A) ≫ ag.counit.app (fs.obj A)) ≫ af.counit.app A =
      pm.inv.app (cs.obj A) ≫ ac.counit.app A)
    (ht : ∀ A, cp.map (tp.inv.app A) ≫ ac.counit.app A = T.hom.app (hs.obj A) ≫ ah.counit.app A)
    {AF : fp.mapHomotopyCategory (ComplexShape.up ℤ) ⊣ fs.mapHomotopyCategory (ComplexShape.up ℤ)}
    {AG : gp.mapHomotopyCategory (ComplexShape.up ℤ) ⊣ gs.mapHomotopyCategory (ComplexShape.up ℤ)}
    {AH : hp.mapHomotopyCategory (ComplexShape.up ℤ) ⊣ hs.mapHomotopyCategory (ComplexShape.up ℤ)}
    (hAF : AF = af.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ))
    (hAG : AG = ag.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ))
    (hAH : AH = ah.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ))
    {e' : gp.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ fp.mapHomotopyCategory (ComplexShape.up ℤ) ≅
      hp.mapHomotopyCategory (ComplexShape.up ℤ)}
    (he' : e' = Functor.mapHomotopyCategoryCompIso pm.symm (ComplexShape.up ℤ) ≪≫
      DCAG.Homology.mapHomotopyCategoryIso T (ComplexShape.up ℤ))
    (K : HomotopyCategory V (ComplexShape.up ℤ)) :
    (fp.mapHomotopyCategory (ComplexShape.up ℤ)).map
        ((gp.mapHomotopyCategory (ComplexShape.up ℤ)).map
            ((Functor.mapHomotopyCategoryCompIso c (ComplexShape.up ℤ)).inv.app K) ≫
          AG.counit.app ((fs.mapHomotopyCategory (ComplexShape.up ℤ)).obj K)) ≫
        AF.counit.app K =
      e'.hom.app ((hs.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫ AH.counit.app K := by
  subst hAF hAG hAH he'
  rw [DCAG.Homology.mapHomotopyCategoryCompIso_trans_mapHomotopyCategoryIso]
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  exact (congrArg (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map
    (mapHomologicalComplex_counit_mates af ag ac ah pc pm tp T c hc k ht K)).trans
    ((HomotopyCategory.quotient V (ComplexShape.up ℤ)).map_comp _ _)

end Homotopy

end CategoryTheory.Adjunction
