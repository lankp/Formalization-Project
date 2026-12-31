/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/BaseChangeSquareGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.CompactSubset.ProperBaseChangeAtAPoint
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianDerivedBaseChangeCriteria
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BasePasting.DerivedTransport
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.ConnectingMapCompatibility
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianDerivedBaseChangeResolution
public import Preliminaries.DerivedCategories.RightDerivedCoEdgeAdjunction

/-!
# The base change morphism on global sections

This file relates the base change morphism of higher direct images to the pullback of cohomology of
global sections. It is stated for functors of abelian categories.

A commutative square of spaces is given by the direct images `f_*`, `g_*`, `f'_*`, `g'_*`, the left
adjoints `g^*` and `(g')^*`, an isomorphism `κ : g'_* ⋙ f_* ≅ f'_* ⋙ g_*`, four functors `Γ` of
global sections, four functors `r` of restriction of scalars, isomorphisms `k_* ⋙ Γ_Y ≅ Γ_X ⋙ r_k`,
and an isomorphism `σ` of the two composites of restrictions. The isomorphisms are compatible with
each other.

## Main results

* `DCAG.Cohomology.RightDerivedCoEdge.baseChange_square_component`: on global sections the base
  change morphism in degree zero is the pullback along `g'`.
* `DCAG.Cohomology.RightDerivedCoEdge.baseChange_homology_globalSections`: the same for the morphism
  on cohomology.
* `DCAG.Cohomology.RightDerivedCoEdge.isIso_globalSections_baseChange_homology`: the base change
  morphism on cohomology is an isomorphism on global sections if the pullback on cohomology is one.

## References

* [Stacks Project, Tag 0732](https://stacks.math.columbia.edu/tag/0732)
* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.RightDerivedCoEdge

variable {MX MY MX' MY' EA EA' EX EX' : Type*} [Category* MX] [Category* MY] [Category* MX']
  [Category* MY'] [Category* EA] [Category* EA'] [Category* EX] [Category* EX']
  [Abelian MX] [Abelian MY] [Abelian MX'] [Abelian MY'] [Abelian EA] [Abelian EA'] [Abelian EX]
  [Abelian EX']
  {fs : MX ⥤ MY} {gs : MY' ⥤ MY} {fs' : MX' ⥤ MY'} {gs' : MX' ⥤ MX}
  {gu : MY ⥤ MY'} {gu' : MX ⥤ MX'} (adj : gu ⊣ gs) (adj' : gu' ⊣ gs')
  {ΓY : MY ⥤ EA} {ΓY' : MY' ⥤ EA'} {ΓX : MX ⥤ EX} {ΓX' : MX' ⥤ EX'}
  {rf : EX ⥤ EA} {rg : EA' ⥤ EA} {rg' : EX' ⥤ EX} {rf' : EX' ⥤ EA'}
  (κ : gs' ⋙ fs ≅ fs' ⋙ gs) (eF : fs ⋙ ΓY ≅ ΓX ⋙ rf) (eG : gs ⋙ ΓY ≅ ΓY' ⋙ rg)
  (eF' : fs' ⋙ ΓY' ≅ ΓX' ⋙ rf') (eG' : gs' ⋙ ΓX ≅ ΓX' ⋙ rg') (σ : rg' ⋙ rf ≅ rf' ⋙ rg)

omit [Abelian MX] [Abelian MY] [Abelian MX'] [Abelian MY'] [Abelian EA] [Abelian EA'] [Abelian EX]
  [Abelian EX'] in
/-- Let `ψ : (g')^*(K) ⟶ L` be a morphism. On global sections the composite
`f_*(K) ⟶ g_*(g^*(f_*(K))) ⟶ g_*(f'_*(L))` of the unit, the base change morphism and `f'_*(ψ)` is
the composite `K ⟶ g'_*((g')^*(K)) ⟶ g'_*(L)` of the unit and `g'_*(ψ)`. -/
theorem baseChange_square_component
    (hD0 : ∀ N : MX', ΓY.map (κ.hom.app N) ≫ eG.hom.app (fs'.obj N) ≫ rg.map (eF'.hom.app N) =
      eF.hom.app (gs'.obj N) ≫ rf.map (eG'.hom.app N) ≫ σ.hom.app (ΓX'.obj N))
    (K : MX) {L : MX'} (ψ : gu'.obj K ⟶ L) :
    ΓY.map (adj.unit.app (fs.obj K) ≫
        gs.map ((DCAG.Cohomology.BaseChange.mate adj adj' fs fs' κ).app K ≫ fs'.map ψ)) ≫
      eG.hom.app (fs'.obj L) ≫ rg.map (eF'.hom.app L) =
    eF.hom.app K ≫ rf.map (ΓX.map (adj'.unit.app K ≫ gs'.map ψ) ≫ eG'.hom.app L) ≫
      σ.hom.app (ΓX'.obj L) := by
  have h := DCAG.Cohomology.BaseChange.unit_comp_map_mate adj adj' fs fs' κ K
  have hn := κ.hom.naturality ψ
  simp only [Functor.comp_map] at hn
  have hmate : adj.unit.app (fs.obj K) ≫
      gs.map ((DCAG.Cohomology.BaseChange.mate adj adj' fs fs' κ).app K ≫ fs'.map ψ) =
        fs.map (adj'.unit.app K ≫ gs'.map ψ) ≫ κ.hom.app L := by
    rw [Functor.map_comp, reassoc_of% h, ← hn, Functor.map_comp, Category.assoc]
  have he := eF.hom.naturality (adj'.unit.app K ≫ gs'.map ψ)
  simp only [Functor.comp_map] at he
  rw [hmate, Functor.map_comp, Category.assoc, hD0, reassoc_of% he]
  simp only [Functor.map_comp, Category.assoc]

section Homology

variable {c : ComplexShape ℕ}
  [fs.Additive] [gs.Additive] [fs'.Additive] [gs'.Additive] [gu.Additive] [gu'.Additive]
  [ΓY.Additive] [ΓY'.Additive] [ΓX.Additive] [ΓX'.Additive] [rf.Additive] [rg.Additive]
  [rg'.Additive] [rf'.Additive]

omit [Abelian MX] [Abelian MY] [Abelian MX'] [Abelian EA] [Abelian EA'] [Abelian EX]
  [Abelian EX'] in
/-- The morphism `g^*(f_*(I)) ⟶ f'_*((g')^*(I)) ⟶ f'_*(J)` of complexes given by the base change
morphism and a morphism `ψ : (g')^*(I) ⟶ J`. -/
def baseChangeComplexMap (I : HomologicalComplex MX c) {J : HomologicalComplex MX' c}
    (ψ : (gu'.mapHomologicalComplex c).obj I ⟶ J) :
    (gu.mapHomologicalComplex c).obj ((fs.mapHomologicalComplex c).obj I) ⟶
      (fs'.mapHomologicalComplex c).obj J :=
  (NatTrans.mapHomologicalComplex (DCAG.Cohomology.BaseChange.mate adj adj' fs fs' κ) c).app I ≫
    (fs'.mapHomologicalComplex c).map ψ

/-- The equality of `baseChange_square_component` for complexes. -/
theorem baseChange_square_complex
    (hD0 : ∀ N : MX', ΓY.map (κ.hom.app N) ≫ eG.hom.app (fs'.obj N) ≫ rg.map (eF'.hom.app N) =
      eF.hom.app (gs'.obj N) ≫ rf.map (eG'.hom.app N) ≫ σ.hom.app (ΓX'.obj N))
    (I : HomologicalComplex MX c) {J : HomologicalComplex MX' c}
    (ψ : (gu'.mapHomologicalComplex c).obj I ⟶ J) :
    ((ΓY.mapHomologicalComplex c).map
        (unitHomologicalComplex adj ((fs.mapHomologicalComplex c).obj I) ≫
          (gs.mapHomologicalComplex c).map
            ((NatTrans.mapHomologicalComplex (DCAG.Cohomology.BaseChange.mate adj adj' fs fs' κ)
              c).app I ≫ (fs'.mapHomologicalComplex c).map ψ)) ≫
        (NatTrans.mapHomologicalComplex eG.hom c).app ((fs'.mapHomologicalComplex c).obj J)) ≫
      (rg.mapHomologicalComplex c).map ((NatIso.mapHomologicalComplex eF' c).app J).hom =
    ((NatIso.mapHomologicalComplex eF c).app I).hom ≫
      (rf.mapHomologicalComplex c).map ((ΓX.mapHomologicalComplex c).map
        (unitHomologicalComplex adj' I ≫ (gs'.mapHomologicalComplex c).map ψ) ≫
          (NatTrans.mapHomologicalComplex eG'.hom c).app J) ≫
      (NatTrans.mapHomologicalComplex σ.hom c).app ((ΓX'.mapHomologicalComplex c).obj J) := by
  ext k
  have h := baseChange_square_component adj adj' κ eF eG eF' eG' σ hD0 (I.X k) (ψ.f k)
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    NatTrans.mapHomologicalComplex_app_f] at h ⊢
  simp only [unitHomologicalComplex, Category.assoc, Functor.map_comp] at h ⊢
  exact h

/-- Let `ψ : (g')^*(I) ⟶ J` be a morphism of complexes. The adjoint of the morphism
`g^*(Hⁿ(f_*(I))) ⟶ Hⁿ(f'_*(J))` given by `baseChangeComplexMap` is on global sections, up to
isomorphisms, the morphism `p₀` on the cohomology of the complexes of global sections given by
`I ⟶ g'_*((g')^*(I)) ⟶ g'_*(J)`. -/
theorem baseChange_homology_globalSections
    [PreservesFiniteLimits gu] [PreservesFiniteColimits gu] [PreservesFiniteLimits gs]
    [PreservesFiniteLimits ΓY] [PreservesFiniteLimits ΓY'] [PreservesFiniteLimits ΓX]
    [PreservesFiniteLimits ΓX'] [PreservesFiniteLimits rg] [PreservesFiniteLimits rf]
    [PreservesFiniteLimits rg'] [PreservesFiniteLimits rf'] [PreservesFiniteColimits rf']
    (hD0 : ∀ N : MX', ΓY.map (κ.hom.app N) ≫ eG.hom.app (fs'.obj N) ≫ rg.map (eF'.hom.app N) =
      eF.hom.app (gs'.obj N) ≫ rf.map (eG'.hom.app N) ≫ σ.hom.app (ΓX'.obj N))
    (I : HomologicalComplex MX c) {J : HomologicalComplex MX' c}
    (ψ : (gu'.mapHomologicalComplex c).obj I ⟶ J) (n : ℕ) {RX : EX} {RX' : EX'}
    (iX : RX ≅ ((ΓX.mapHomologicalComplex c).obj I).homology n)
    (jX : RX' ≅ ((ΓX'.mapHomologicalComplex c).obj J).homology n) (p₀ : RX ⟶ rg'.obj RX')
    (hp : iX.inv ≫ p₀ = HomologicalComplex.homologyMap ((ΓX.mapHomologicalComplex c).map
        (unitHomologicalComplex adj' I ≫ (gs'.mapHomologicalComplex c).map ψ) ≫
          (NatTrans.mapHomologicalComplex eG'.hom c).app J) n ≫
        homologyToMapHomology rg' ((ΓX'.mapHomologicalComplex c).obj J) n ≫ rg'.map jX.inv) :
    homologyToMapHomology ΓY ((fs.mapHomologicalComplex c).obj I) n ≫
        ΓY.map (adj.unit.app (((fs.mapHomologicalComplex c).obj I).homology n)) ≫
        eG.hom.app (gu.obj (((fs.mapHomologicalComplex c).obj I).homology n)) ≫
        rg.map (ΓY'.map (inv (homologyToMapHomology gu ((fs.mapHomologicalComplex c).obj I) n) ≫
          HomologicalComplex.homologyMap (baseChangeComplexMap adj adj' κ I ψ) n)) =
      (HomologicalComplex.homologyMap ((NatIso.mapHomologicalComplex eF c).app I).hom n ≫
          homologyToMapHomology rf ((ΓX.mapHomologicalComplex c).obj I) n ≫ rf.map iX.inv) ≫
        (rf.map p₀ ≫ σ.hom.app RX') ≫
        rg.map (rf'.map jX.hom ≫
          inv (homologyToMapHomology rf' ((ΓX'.mapHomologicalComplex c).obj J) n) ≫
          HomologicalComplex.homologyMap ((NatIso.mapHomologicalComplex eF' c).app J).inv n ≫
          homologyToMapHomology ΓY' ((fs'.mapHomologicalComplex c).obj J) n) := by
  have L := homologyToMapHomology_comp_unit_comp_natIso_comp_map adj ΓY ΓY' rg eG
    ((fs.mapHomologicalComplex c).obj I) ((fs'.mapHomologicalComplex c).obj J)
    ((NatTrans.mapHomologicalComplex (DCAG.Cohomology.BaseChange.mate adj adj' fs fs' κ)
      c).app I ≫ (fs'.mapHomologicalComplex c).map ψ) n
  have Sq := homologyMap_comp_homologyToMapHomology_of_square σ
    (C₁ := (ΓY.mapHomologicalComplex c).obj ((fs.mapHomologicalComplex c).obj I))
    (C₂ := (ΓX.mapHomologicalComplex c).obj I)
    (D₁ := (ΓY'.mapHomologicalComplex c).obj ((fs'.mapHomologicalComplex c).obj J))
    (D₂ := (ΓX'.mapHomologicalComplex c).obj J)
    ((NatIso.mapHomologicalComplex eF c).app I) ((NatIso.mapHomologicalComplex eF' c).app J)
    ((ΓX.mapHomologicalComplex c).map
      (unitHomologicalComplex adj' I ≫ (gs'.mapHomologicalComplex c).map ψ) ≫
        (NatTrans.mapHomologicalComplex eG'.hom c).app J)
    _ (baseChange_square_complex adj adj' κ eF eG eF' eG' σ hD0 I ψ) n iX jX p₀ hp
  rw [baseChangeComplexMap, L, ← Category.assoc, ← Category.assoc,
    ← HomologicalComplex.homologyMap_comp, Sq]
  simp only [Functor.map_comp, Category.assoc]

end Homology

/-- Let `L ⊣ R` be an adjunction and `u ≫ R(θ) = x ≫ p ≫ R(y)`, where `x` and `y` are isomorphisms.
If the adjoints of `u` and `p` are isomorphisms, then so is `θ`. -/
theorem isIso_of_transpose_eq {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B} {R : B ⥤ A}
    (adj : L ⊣ R) {M N : A} {P P' Q : B} (u : M ⟶ R.obj P) (θ : P ⟶ P') (x : M ⟶ N)
    (p : N ⟶ R.obj Q) (y : Q ⟶ P') [IsIso ((adj.homEquiv _ _).symm u)] [IsIso x]
    [IsIso ((adj.homEquiv _ _).symm p)] [IsIso y] (h : u ≫ R.map θ = x ≫ p ≫ R.map y) :
    IsIso θ := by
  have h' := congrArg (adj.homEquiv _ _).symm h
  rw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_left_symm,
    Adjunction.homEquiv_naturality_right_symm] at h'
  have : IsIso ((adj.homEquiv _ _).symm u ≫ θ) := by
    rw [h']
    infer_instance
  exact IsIso.of_isIso_comp_left ((adj.homEquiv _ _).symm u) θ

/-- The case of `isIso_of_transpose_eq` in which the morphism on the left is a composite with an
isomorphism. -/
theorem isIso_of_comp_transpose_eq {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B}
    {R : B ⥤ A} (adj : L ⊣ R) {M₀ M M' N : A} {P P' Q : B} (E : M₀ ⟶ M) (a : M ⟶ M')
    (b : M' ⟶ R.obj P) (θ : P ⟶ P') (e : M₀ ⟶ N) (p : N ⟶ R.obj Q) (y : Q ⟶ P') [IsIso E]
    [IsIso ((adj.homEquiv _ _).symm (a ≫ b))] [IsIso e] [IsIso ((adj.homEquiv _ _).symm p)]
    [IsIso y] (h : E ≫ a ≫ b ≫ R.map θ = e ≫ p ≫ R.map y) : IsIso θ :=
  isIso_of_transpose_eq adj (a ≫ b) θ (inv E ≫ e) p y (by
    rw [← cancel_epi E]
    simpa only [Category.assoc, IsIso.hom_inv_id_assoc] using h)

/-- The form of `isIso_of_comp_transpose_eq` in which the morphisms with an invertible adjoint are
given by equalities. -/
theorem isIso_of_comp_transpose_eq_of_eq {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B}
    {R : B ⥤ A} (adj : L ⊣ R) {M₀ M M' N : A} {P P' Q : B} (E : M₀ ⟶ M) (a : M ⟶ M')
    (b : M' ⟶ R.obj P) (v : M ⟶ R.obj P) (hv : a ≫ b = v) (θ : P ⟶ P') (e : M₀ ⟶ N)
    (p p' : N ⟶ R.obj Q) (hp : p = p') (y : Q ⟶ P') (hE : IsIso E)
    (hv' : IsIso ((adj.homEquiv _ _).symm v)) (he : IsIso e)
    (hp' : IsIso ((adj.homEquiv _ _).symm p')) (hy : IsIso y)
    (h : E ≫ a ≫ b ≫ R.map θ = e ≫ p ≫ R.map y) : IsIso θ := by
  subst hv hp
  exact isIso_of_comp_transpose_eq adj E a b θ e p y h

section Homology'

variable {c : ComplexShape ℕ}
  [fs.Additive] [gs.Additive] [fs'.Additive] [gs'.Additive] [gu.Additive] [gu'.Additive]
  [ΓY.Additive] [ΓY'.Additive] [ΓX.Additive] [ΓX'.Additive] [rf.Additive] [rg.Additive]
  [rg'.Additive] [rf'.Additive]

/-- In the situation of `baseChange_homology_globalSections`, the morphism
`g^*(Hⁿ(f_*(I))) ⟶ Hⁿ(f'_*(J))` is an isomorphism on global sections if the adjoint of the pullback
on the cohomology of global sections is one, and if global sections commute with `g^*` and with
cohomology. -/
theorem isIso_globalSections_baseChange_homology
    [PreservesFiniteLimits gu] [PreservesFiniteColimits gu] [PreservesFiniteLimits gs]
    [PreservesFiniteLimits ΓY] [PreservesFiniteLimits ΓY'] [PreservesFiniteLimits ΓX]
    [PreservesFiniteLimits ΓX'] [PreservesFiniteLimits rg] [PreservesFiniteLimits rf]
    [PreservesFiniteColimits rf] [PreservesFiniteLimits rg'] [PreservesFiniteLimits rf']
    [PreservesFiniteColimits rf']
    (hD0 : ∀ N : MX', ΓY.map (κ.hom.app N) ≫ eG.hom.app (fs'.obj N) ≫ rg.map (eF'.hom.app N) =
      eF.hom.app (gs'.obj N) ≫ rf.map (eG'.hom.app N) ≫ σ.hom.app (ΓX'.obj N))
    (I : HomologicalComplex MX c) {J : HomologicalComplex MX' c}
    (ψ : (gu'.mapHomologicalComplex c).obj I ⟶ J) (n : ℕ) {RX : EX} {RX' : EX'}
    (iX : RX ≅ ((ΓX.mapHomologicalComplex c).obj I).homology n)
    (jX : RX' ≅ ((ΓX'.mapHomologicalComplex c).obj J).homology n) (p₀ : RX ⟶ rg'.obj RX')
    (hp : iX.inv ≫ p₀ = HomologicalComplex.homologyMap ((ΓX.mapHomologicalComplex c).map
        (unitHomologicalComplex adj' I ≫ (gs'.mapHomologicalComplex c).map ψ) ≫
          (NatTrans.mapHomologicalComplex eG'.hom c).app J) n ≫
        homologyToMapHomology rg' ((ΓX'.mapHomologicalComplex c).obj J) n ≫ rg'.map jX.inv)
    {Lx : EA ⥤ EA'} (adjE : Lx ⊣ rg)
    (v : ΓY.obj (((fs.mapHomologicalComplex c).obj I).homology n) ⟶
      rg.obj (ΓY'.obj (gu.obj (((fs.mapHomologicalComplex c).obj I).homology n))))
    (hv : ΓY.map (adj.unit.app (((fs.mapHomologicalComplex c).obj I).homology n)) ≫
      eG.hom.app (gu.obj (((fs.mapHomologicalComplex c).obj I).homology n)) = v)
    (hv' : IsIso ((adjE.homEquiv _ _).symm v)) (p' : rf.obj RX ⟶ rg.obj (rf'.obj RX'))
    (hpp : rf.map p₀ ≫ σ.hom.app RX' = p') (hp' : IsIso ((adjE.homEquiv _ _).symm p'))
    (hE : IsIso (homologyToMapHomology ΓY ((fs.mapHomologicalComplex c).obj I) n))
    (hE' : IsIso (homologyToMapHomology ΓY' ((fs'.mapHomologicalComplex c).obj J) n)) :
    IsIso (ΓY'.map (inv (homologyToMapHomology gu ((fs.mapHomologicalComplex c).obj I) n) ≫
      HomologicalComplex.homologyMap (baseChangeComplexMap adj adj' κ I ψ) n)) :=
  isIso_of_comp_transpose_eq_of_eq adjE _ _ _ v hv _ _ _ p' hpp _ hE hv' inferInstance hp'
    inferInstance
    (baseChange_homology_globalSections adj adj' κ eF eG eF' eG' σ hD0 I ψ n iX jX p₀ hp)

end Homology'

section Derived

attribute [local instance] HasDerivedCategory.standard

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  (F : A ⥤ B) (F' : C ⥤ D) (G : B ⥤ D) (G' : A ⥤ C)
  [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]
  [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  (τ : F ⋙ G ⟶ G' ⋙ F')
  (e : G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
    DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus)
  {P : D ⥤ B} {P' : C ⥤ A} {Fm : A ⥤ B} {F'm : C ⥤ D}
  [Fm.Additive] [F'm.Additive]

/-- Let `τ : F ⋙ G ⟶ G' ⋙ F'` be the base change morphism of an isomorphism `κ`. If the morphism
`baseChangeComplexMap` is a quasi-isomorphism for an injective resolution `I` of `X` and a
quasi-isomorphism `ψ : G'(I) ⟶ J` to an injective resolution of `G'(X)`, then the base change
morphism of the derived functors is an isomorphism at `X` in degree zero. -/
theorem isIso_derived_app_single_of_quasiIso_baseChangeComplexMap (adj : G ⊣ P) (adj' : G' ⊣ P')
    (κ : P' ⋙ Fm ≅ F'm ⋙ P) (α : F ≅ Fm) (β : F' ≅ F'm)
    (hτ : τ = Functor.whiskerRight α.hom G ≫
      DCAG.Cohomology.BaseChange.mate adj adj' Fm F'm κ ≫ Functor.whiskerLeft G' β.inv)
    (X : A) {Z : C} (J : InjectiveResolution Z)
    (ψ : (G'.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (injectiveResolution X).cocomplex ⟶ J.cocomplex) [QuasiIso ψ]
    (h : QuasiIso (baseChangeComplexMap adj adj' κ (injectiveResolution X).cocomplex ψ)) :
    IsIso ((DCAG.Cohomology.BaseChange.derived F F' G G' τ e).app
      ((DerivedCategory.Plus.singleFunctor A 0).obj X)) :=
  DCAG.Cohomology.BaseChange.isIso_derived_app_single_of_quasiIso_cocomplex F F' G G' τ e X J ψ
    (DCAG.Cohomology.BaseChange.quasiIso_comp_mapHomologicalComplex_of_eq_whisker F F' G G' τ
      α β _ hτ _ ψ h)

end Derived

end DCAG.Cohomology.RightDerivedCoEdge

end
