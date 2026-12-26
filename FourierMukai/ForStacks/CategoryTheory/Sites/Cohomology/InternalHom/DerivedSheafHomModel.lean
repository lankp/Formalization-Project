/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.MapDerivedCategoryModel
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedHomRestriction
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedHomSliceTransport
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedSectionsOnDerivedObjects
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.SheafHomSiteEquivalenceModels
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.SheafHomSiteEquivalenceNaturality

/-!
# Restriction of the derived sheaf hom, on representatives

Let $K$ and $L$ be objects of $D(\mathcal O)$ on a ringed site, represented by a complex $A$ and a
K-injective complex $I$.  Then $R\mathcal{H}om(K, L)$ is represented by the complex
$\mathcal{H}om^\bullet(A, I)$.  This file shows that, for any such representatives, the restriction
$R\mathcal{H}om(K, L)|_U \cong R\mathcal{H}om(K|_U, L|_U)$ to an object $U$ of the site
([Stacks, Tag 08JB]) and the transport of $R\mathcal{H}om(K, L)$ along an equivalence of ringed
sites are the classes of the corresponding isomorphisms of complexes of homomorphisms.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedSheafHomModelIso`: the isomorphism
  $R\mathcal{H}om(K, L) \cong \mathcal{H}om^\bullet(A, I)$ of $D(\mathcal O)$.

## Main results

* `AlgebraicGeometry.RingedSite.derivedHomRestriction_hom_comp_modelIso`: the case of a
  restriction.
* `AlgebraicGeometry.RingedSite.siteEquivDerivedSheafHomIso_hom_comp_modelIso`: the case of an
  equivalence of ringed sites.
* `AlgebraicGeometry.RingedSite.sliceEquivTransportDerivedSheafHomIso_hom_comp_modelIso`: the case
  of a restriction followed by an equivalence of ringed sites, as for an open immersion of
  schemes.
* `AlgebraicGeometry.RingedSite.sliceEquivTransportComplexMap_apply`: the map of complexes on
  local sections.

## Implementation notes

AxiomMath describes the restriction at the classes $Q(A)$ and $Q(I)$
(`AlgebraicGeometry.RingedSite.derivedHomRestriction_model`) and defines the transport by chosen
representatives; the statements here are for arbitrary representatives, by naturality in both
variables.

## References

* [Stacks, Tags 08DL, 08JB, 0A97]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.DerivedCategoryComparisons
open Stacks.SheafOfModules.Tensor (ringSheaf)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry.RingedSite

/-- For a complex $A$ representing $K$ and a K-injective complex $I$ representing $L$, the derived
sheaf hom $R\mathcal{H}om(K, L)$ is the class of the complex $\mathcal{H}om^\bullet(A, I)$
(`AlgebraicGeometry.RingedSite.derivedSheafHomComparison`, [Stacks, Tag 0A97]). -/
def derivedSheafHomModelIso (X : RingedSite.{u, u, u})
    {K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} [I.IsKInjective]
    (eA : DerivedCategory.Q.obj A ≅ K) (eI : DerivedCategory.Q.obj I ≅ L) :
    ((derivedSheafHomBifunctor X).obj (op K)).obj L ≅
      DerivedCategory.Q.obj (sheafHomComplex X A I).obj :=
  derivedSheafHomObjectsModelIso X eA eI ≪≫ derivedSheafHomComparison X A I

/-- The isomorphism `derivedSheafHomModelIso` for the representatives $A$ of $K' \cong K$ and $I$ of
$L' \cong L$ obtained from representatives of $K$ and $L$. -/
theorem derivedSheafHomModelIso_trans (X : RingedSite.{u, u, u})
    {K K' L L' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} [I.IsKInjective]
    (eA : DerivedCategory.Q.obj A ≅ K) (eI : DerivedCategory.Q.obj I ≅ L)
    (k : K ≅ K') (l : L ≅ L') :
    ((derivedSheafHomBifunctor X).map k.hom.op).app L' ≫
        ((derivedSheafHomBifunctor X).obj (op K)).map l.inv ≫
          (derivedSheafHomModelIso X eA eI).hom =
      (derivedSheafHomModelIso X (eA ≪≫ k) (eI ≪≫ l)).hom := by
  have hA := NatTrans.congr_app ((derivedSheafHomBifunctor X).map_comp k.hom.op eA.hom.op) L'
  have hn := ((derivedSheafHomBifunctor X).map eA.hom.op).naturality l.inv
  have hI := ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).map_comp
    l.inv eI.inv
  simp only [derivedSheafHomModelIso, derivedSheafHomObjectsModelIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.op_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc,
    op_comp]
  rw [hI, Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc,
    reassoc_of% hn]

section SiteEquivalence

variable {X Y : RingedSite.{u, u, u}} (eqv : Y.C ≌ X.C)
  [eqv.functor.IsContinuous Y.J X.J] [eqv.inverse.IsContinuous X.J Y.J]
  (φ : ringSheaf Y.O ⟶
    (eqv.functor.sheafPushforwardContinuous RingCat.{u} Y.J X.J).obj (ringSheaf X.O))
  (ψ : ringSheaf X.O ⟶
    (eqv.inverse.sheafPushforwardContinuous RingCat.{u} X.J Y.J).obj (ringSheaf Y.O))
  (H₁ : Functor.whiskerRight (NatTrans.op eqv.counit) (ringSheaf X.O).obj =
    ψ.hom ≫ eqv.inverse.op.whiskerLeft φ.hom)
  (H₂ : φ.hom ≫ eqv.functor.op.whiskerLeft ψ.hom ≫
    Functor.whiskerRight (NatTrans.op eqv.unit) (ringSheaf Y.O).obj = 𝟙 (ringSheaf Y.O).obj)
  [PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ)]
  [PreservesFiniteColimits (SheafOfModules.pushforward.{u} φ)]
  {K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
  {N I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} [I.IsKInjective]
  (eN : DerivedCategory.Q.obj N ≅ K) (eI : DerivedCategory.Q.obj I ≅ L)

/-- The transport of the derived sheaf hom along an equivalence of ringed sites is given by any
representatives $N$ of $K$ and $I$ of $L$, with $I$ K-injective. -/
theorem siteEquivDerivedSheafHomIso_hom_eq_modelIso :
    (siteEquivDerivedSheafHomIso eqv φ ψ H₁ H₂ K L).hom =
      (siteEquivDerivedSheafHomModelIsoOfIso eqv φ ψ H₁ H₂ eN eI).hom := by
  have := pushComplex_isKInjective eqv φ ψ H₁ H₂ I
  have := pushComplex_isKInjective eqv φ ψ H₁ H₂ (kInjectiveModel X L)
  obtain ⟨b, hb⟩ := exists_Q_map_eq_of_isKInjective X
    ((kInjectiveModelIso X L).hom ≫ 𝟙 L ≫ eI.inv)
  have h := siteEquivDerivedSheafHomModelIso_natural_right eqv φ ψ H₁ H₂ eN
    (kInjectiveModelIso X L) eI (𝟙 L) b hb
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id] at h
  rw [h, siteEquivDerivedSheafHomIso_eq_modelIso]
  exact (siteEquivDerivedSheafHomIsoOfModels_hom_eq eqv φ ψ H₁ H₂ (kInjectiveModelIso X L)
    (DerivedCategory.Q.objObjPreimageIso K)).trans
    (siteEquivDerivedSheafHomIsoOfModels_hom_eq eqv φ ψ H₁ H₂ (kInjectiveModelIso X L) eN).symm

/-- For representatives $N$ of $K$ and $I$ of $L$, with $I$ K-injective, the transport
$\varphi_* R\mathcal{H}om(K, L) \cong R\mathcal{H}om(\varphi_* K, \varphi_* L)$ along an equivalence
of ringed sites is the class of the isomorphism of complexes
$\varphi_* \mathcal{H}om^\bullet(N, I) \cong
\mathcal{H}om^\bullet(\varphi_* N, \varphi_* I)$. -/
theorem siteEquivDerivedSheafHomIso_hom_comp_modelIso
    [((pushComplex eqv φ).obj I).IsKInjective] :
    (siteEquivDerivedSheafHomIso eqv φ ψ H₁ H₂ K L).hom ≫
        (derivedSheafHomModelIso Y (pushModelIso eqv φ eN) (pushModelIso eqv φ eI)).hom =
      (SheafOfModules.pushforward.{u} φ).mapDerivedCategory.map
          (derivedSheafHomModelIso X eN eI).hom ≫
        (SheafOfModules.pushforward.{u} φ).mapDerivedCategoryFactors.hom.app
          (sheafHomComplex X N I).obj ≫
        DerivedCategory.Q.map (siteEquivSheafHomComplexIso eqv φ ψ H₁ H₂ N I).hom := by
  rw [siteEquivDerivedSheafHomIso_hom_eq_modelIso eqv φ ψ H₁ H₂ eN eI]
  simp only [siteEquivDerivedSheafHomModelIsoOfIso, derivedSheafHomModelIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

end SiteEquivalence

/-- The pasting of three commutative squares used for the restriction. -/
private lemma comp_eq_of_squares {D : Type*} [Category D] {a b c c₁ d a' b' c' e f g h : D}
    {F₁ : a ⟶ b} {F₂ : b ⟶ c} {s : c ⟶ c₁} {s₁ : c₁ ⟶ d} {s₂ : d ⟶ h} {i₀ : a ⟶ a'} {i₁ : b ⟶ b'}
    {i₂ : c ⟶ c'} {G₁ : a' ⟶ b'} {G₂ : b' ⟶ c'} {T : c' ⟶ h} {n : c' ⟶ f} {n' : b' ⟶ e}
    {G₂' : e ⟶ f} {m : f ⟶ g} {C : g ⟶ h} {R₁ : a' ⟶ e} {R₂ : e ⟶ g}
    (h₁ : F₁ ≫ i₁ = i₀ ≫ G₁) (h₂ : F₂ ≫ i₂ = i₁ ≫ G₂) (h₃ : i₂ ≫ T = (s ≫ s₁) ≫ s₂)
    (h₄ : G₂ ≫ n = n' ≫ G₂') (h₅ : T = n ≫ m ≫ C) (h₆ : R₁ = G₁ ≫ n') (h₇ : R₂ = G₂' ≫ m) :
    i₀ ≫ (R₁ ≫ R₂) ≫ C = (F₁ ≫ F₂ ≫ s) ≫ s₁ ≫ s₂ := by
  simp only [Category.assoc] at h₃ ⊢
  rw [← h₃, reassoc_of% h₂, reassoc_of% h₁, h₅, reassoc_of% h₄, h₆, h₇]
  simp only [Category.assoc]

section Restriction

variable (X : RingedSite.{u, u, u}) (U : X.C)
  [HasSheafify X.J AddCommGrpCat.{u}] [HasSheafify (X.over U).J AddCommGrpCat.{u}]
  [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U)]
  [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U)]
  {K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
  {A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} [I.IsKInjective]
  (eA : DerivedCategory.Q.obj A ≅ K) (eI : DerivedCategory.Q.obj I ≅ L)

/-- For representatives $A$ of $K$ and $I$ of $L$, with $I$ K-injective, the isomorphism
$R\mathcal{H}om(K, L)|_U \cong R\mathcal{H}om(K|_U, L|_U)$ of [Stacks, Tag 08JB] is the class of the
restriction map $\mathcal{H}om^\bullet(A, I)|_U \to \mathcal{H}om^\bullet(A|_U, I|_U)$ of
complexes. -/
theorem derivedHomRestriction_hom_comp_modelIso
    [CochainComplex.IsKInjective (show CochainComplex (SheafOfModules.{u}
      (ringSheaf (X.over U).O)) ℤ from restrictComplex X I U)] :
    ((derivedHomRestriction X U).iso K L).hom ≫
        (derivedSheafHomModelIso (X.over U) (restrictModelIso X U eA)
          (restrictModelIso X U eI)).hom =
      (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map
          (derivedSheafHomModelIso X eA eI).hom ≫
        (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategoryFactors.hom.app
          (sheafHomComplex X A I).obj ≫
        DerivedCategory.Q.map ((derivedHomRestriction X U).complexMap A I) := by
  have hm := derivedHomRestriction_model X U A I
  have hl := (derivedHomRestriction X U).natural_left (L := L) eA.hom
  have hr := (derivedHomRestriction X U).natural_right (K := DerivedCategory.Q.obj A) eI.inv
  have hn := ((derivedSheafHomBifunctor (X.over U)).map
    (restrictionComparison X U A).inv.op).naturality
      ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map eI.inv)
  have hA : (((derivedSheafHomBifunctor (X.over U)).map (restrictModelIso X U eA).hom.op).app
        ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.obj L)) =
      ((derivedSheafHomBifunctor (X.over U)).map
          ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map eA.hom).op).app
            ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.obj L) ≫
        ((derivedSheafHomBifunctor (X.over U)).map (restrictionComparison X U A).inv.op).app
          ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.obj L) :=
    NatTrans.congr_app ((derivedSheafHomBifunctor (X.over U)).map_comp
      ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map eA.hom).op
      (restrictionComparison X U A).inv.op) _
  have hI := ((derivedSheafHomBifunctor (X.over U)).obj
    (op (DerivedCategory.Q.obj (restrictComplex X A U)))).map_comp
      ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map eI.inv)
      (restrictionComparison X U I).hom
  have h := comp_eq_of_squares hl hr hm hn
    (C := (derivedSheafHomComparison (X.over U) (restrictComplex X A U)
      (restrictComplex X I U)).hom) rfl hA hI
  refine h.trans (congrArg (· ≫ _) ?_)
  exact ((Functor.map_comp _ _ _).trans ((eq_whisker (Functor.map_comp _ _ _) _).trans
    (Category.assoc _ _ _))).symm

end Restriction

/-- The pasting of the squares used for a restriction followed by an equivalence. -/
private lemma comp_eq_of_transports {D : Type*} [Category D] {a a₁ a₂ a₃ a₄ z a₅ a₆ a₇ : D}
    {c₀ : a ⟶ a₁} {g₁ : a₁ ⟶ a₂} {s : a₂ ⟶ a₃} {b₁ : a₃ ⟶ a₄} {b₂ : a₄ ⟶ a₅} {m : a₅ ⟶ z}
    {m' : a₃ ⟶ z} {gm : a₂ ⟶ a₆} {fG : a₆ ⟶ a₇} {qs : a₇ ⟶ z} {b₀ b₀' b₃ b₄ : D}
    {gp : a₁ ⟶ b₀} {gf : b₀ ⟶ b₃} {gq : b₃ ⟶ a₆} {t : a ⟶ b₀'} {c₁ : b₀' ⟶ b₀} {f : b₀' ⟶ b₄}
    {fG' : b₃ ⟶ b₄} {qc : b₄ ⟶ a₇} {q : b₄ ⟶ z}
    (k₃ : b₁ ≫ b₂ ≫ m = m') (k₂ : s ≫ m' = gm ≫ fG ≫ qs) (k₁ : g₁ ≫ gm = gp ≫ gf ≫ gq)
    (n₁ : c₀ ≫ gp = t ≫ c₁) (n₂ : gq ≫ fG = fG' ≫ qc) (k₄ : c₁ ≫ gf ≫ fG' = f)
    (k₅ : q = qc ≫ qs) :
    (c₀ ≫ g₁ ≫ s ≫ b₁ ≫ b₂) ≫ m = t ≫ f ≫ q := by
  simp only [Category.assoc]
  rw [k₃, k₂, reassoc_of% k₁, reassoc_of% n₁, reassoc_of% n₂, ← k₄, k₅]
  simp only [Category.assoc]

section Composite

variable {C₁ C₂ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory C₁] [Category* C₂]
  [Abelian C₂] [HasDerivedCategory C₂]
  (P : C₁ ⥤ C₂) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]

/-- The model isomorphism of `RℋHom` at the representatives given by a composite `P ⋙ G`, and at
those given by `P` and `G` one after the other. -/
private theorem derivedSheafHomModelIso_comp {Y : RingedSite.{u, u, u}}
    (G : C₂ ⥤ SheafOfModules.{u} (ringSheaf Y.O)) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {K L : DerivedCategory C₁} {A I : CochainComplex C₁ ℤ}
    [hPG : CochainComplex.IsKInjective (((P ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
    (eA : DerivedCategory.Q.obj A ≅ K) (eI : DerivedCategory.Q.obj I ≅ L) :
    haveI : CochainComplex.IsKInjective ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := hPG
    ((derivedSheafHomBifunctor Y).map ((mapDerivedCategoryCompIso P G).app K).hom.op).app _ ≫
        ((derivedSheafHomBifunctor Y).obj (op _)).map
          ((mapDerivedCategoryCompIso P G).app L).inv ≫
        (derivedSheafHomModelIso Y ((P ⋙ G).mapDerivedCategoryModelIso eA)
          ((P ⋙ G).mapDerivedCategoryModelIso eI)).hom =
      (derivedSheafHomModelIso Y (G.mapDerivedCategoryModelIso (P.mapDerivedCategoryModelIso eA))
        (G.mapDerivedCategoryModelIso (P.mapDerivedCategoryModelIso eI))).hom := by
  have h := derivedSheafHomModelIso_trans Y ((P ⋙ G).mapDerivedCategoryModelIso eA)
    ((P ⋙ G).mapDerivedCategoryModelIso eI) ((mapDerivedCategoryCompIso P G).app K)
    ((mapDerivedCategoryCompIso P G).app L)
  have hA := Functor.mapDerivedCategoryModelIso_comp P G eA
  have hI := Functor.mapDerivedCategoryModelIso_comp P G eI
  rw [hA, hI] at h
  exact h

/-- The pasting of the squares for two exact functors: if `e` and `s` are, on models, the maps of
complexes `f` and `g`, then their composite for `P ⋙ G` is the composite of `f` and `g`. -/
private theorem transports_comp_modelIso {C₃ : Type*} [Category* C₃] [Abelian C₃]
    [HasDerivedCategory C₃] (G : C₂ ⥤ C₃) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {H : DerivedCategory C₁} {H₁ : DerivedCategory C₂}
    {H₂ H₃ H₄ : DerivedCategory C₃} {M : CochainComplex C₁ ℤ} {M₁ : CochainComplex C₂ ℤ}
    {M₂ : CochainComplex C₃ ℤ} {m : H ⟶ DerivedCategory.Q.obj M}
    {m₁ : H₁ ⟶ DerivedCategory.Q.obj M₁} {m₂ : H₂ ⟶ DerivedCategory.Q.obj M₂}
    {m₄ : H₄ ⟶ DerivedCategory.Q.obj M₂} {e : P.mapDerivedCategory.obj H ⟶ H₁}
    {s : G.mapDerivedCategory.obj H₁ ⟶ H₂} {b₁ : H₂ ⟶ H₃} {b₂ : H₃ ⟶ H₄}
    {f : (P.mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶ M₁}
    {g : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj M₁ ⟶ M₂}
    (h₁ : e ≫ m₁ = P.mapDerivedCategory.map m ≫ P.mapDerivedCategoryFactors.hom.app M ≫
      DerivedCategory.Q.map f)
    (h₂ : s ≫ m₂ = G.mapDerivedCategory.map m₁ ≫ G.mapDerivedCategoryFactors.hom.app M₁ ≫
      DerivedCategory.Q.map g) (h₃ : b₁ ≫ b₂ ≫ m₄ = m₂) :
    ((mapDerivedCategoryCompIso P G).hom.app H ≫ G.mapDerivedCategory.map e ≫ s ≫ b₁ ≫ b₂) ≫
        m₄ = (P ⋙ G).mapDerivedCategory.map m ≫ (P ⋙ G).mapDerivedCategoryFactors.hom.app M ≫
      DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫ g) :=
  comp_eq_of_transports h₃ h₂
    ((G.mapDerivedCategory.map_comp _ _).symm.trans ((congrArg _ h₁).trans
      ((G.mapDerivedCategory.map_comp _ _).trans
        (whisker_eq _ (G.mapDerivedCategory.map_comp _ _)))))
    ((mapDerivedCategoryCompIso P G).hom.naturality _).symm
    (G.mapDerivedCategoryFactors.hom.naturality _)
    (mapDerivedCategoryCompIso_hom_comp_factors P G M) (DerivedCategory.Q.map_comp _ _)

end Composite

section SliceEquivalence

variable {X Y : RingedSite.{u, u, u}} (U : X.C) (eqv : Y.C ≌ (X.over U).C)
  [eqv.functor.IsContinuous Y.J (X.over U).J] [eqv.inverse.IsContinuous (X.over U).J Y.J]
  (φ : ringSheaf Y.O ⟶ (eqv.functor.sheafPushforwardContinuous RingCat.{u} Y.J (X.over U).J).obj
      (ringSheaf (X.over U).O)) [IsIso φ]
  [hl : PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U)]
  [hc : PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U)]
  [HasSheafify X.J AddCommGrpCat.{u}] [HasSheafify (X.over U).J AddCommGrpCat.{u}]
  {K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
  {A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} [I.IsKInjective]
  (eA : DerivedCategory.Q.obj A ≅ K) (eI : DerivedCategory.Q.obj I ≅ L)

/-- For an object $U$ of a ringed site $X$ and an equivalence of ringed sites from $Y$ to the slice
at $U$, the map of complexes $\mathcal{H}om^\bullet(A, I)|_Y \to
\mathcal{H}om^\bullet(A|_Y, I|_Y)$. -/
def sliceEquivTransportComplexMap (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    ((sliceEquivTransport U eqv φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (sheafHomComplex X A I).obj ⟶
      (sheafHomComplex Y
        (((sliceEquivTransport U eqv φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
        (((sliceEquivTransport U eqv φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).obj :=
  (pushComplex (X := X.over U) (Y := Y) eqv φ).map ((derivedHomRestriction X U).complexMap A I) ≫
    (siteEquivSheafHomComplexIsoOfIso (X := X.over U) (Y := Y) eqv φ (restrictComplex X A U)
      (restrictComplex X I U)).hom

/-- On local homogeneous cochains the map `sliceEquivTransportComplexMap` is the identity: the
image of a section $s$ of $\mathcal{H}om^\bullet(A, I)$ over an object of the slice carries a local
section $x$ of $A|_Y$ to $s(x)$. -/
theorem sliceEquivTransportComplexMap_apply
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (W : Y.C) (n p q : ℤ)
    (hpq : p + n = q)
    (s : ((sheafHomComplex X A I).obj.X n).val.obj (op (eqv.functor.obj W).left))
    {Z : Y.C} (g : Z ⟶ W) (x : (A.X p).val.obj (op (eqv.functor.obj Z).left)) :
    ((AddCommGrpCat.Hom.hom
      (((sheafHomComplex Y
        (((sliceEquivTransport U eqv φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
        (((sliceEquivTransport U eqv φ).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)).sectionsIso W).hom.f n)
      (((sliceEquivTransportComplexMap U eqv φ A I).f n).val.app (op W) s)).v p q hpq).val.app
          (op (Over.mk g)) x =
    ((AddCommGrpCat.Hom.hom
      (((sheafHomComplex X A I).sectionsIso (eqv.functor.obj W).left).hom.f n) s).v
        p q hpq).val.app (op (Over.mk (eqv.functor.map g).left)) x := by
  refine (siteEquivSectionIso_apply_section (X := X.over U) (Y := Y) eqv φ
    (Stacks.SheafOfModules.InternalHom.psiOfIso eqv φ)
    (Stacks.SheafOfModules.InternalHom.psiOfIso_counit eqv φ)
    (Stacks.SheafOfModules.InternalHom.psiOfIso_unit eqv φ)
    (restrictComplex X A U) (restrictComplex X I U) W n p q hpq
    ((((derivedHomRestriction X U).complexMap A I).f n).val.app (op (eqv.functor.obj W)) s)
    g x).trans ?_
  exact DerivedHomRestriction.complexMap_apply X U (derivedHomRestriction X U) A I
    (op (eqv.functor.obj W)) (op (Over.mk (eqv.functor.map g))) n p q hpq s x

/-- For representatives $A$ of $K$ and $I$ of $L$, with $I$ K-injective, the isomorphism
$R\mathcal{H}om(K, L)|_Y \cong R\mathcal{H}om(K|_Y, L|_Y)$ for the restriction to an object followed
by an equivalence of ringed sites is the class of `sliceEquivTransportComplexMap`. -/
theorem sliceEquivTransportDerivedSheafHomIso_hom_comp_modelIso
    [CochainComplex.IsKInjective
      (((sliceEquivTransport U eqv φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)] :
    haveI := sliceEquivTransport_preservesFiniteLimits U eqv φ
    haveI := sliceEquivTransport_preservesFiniteColimits U eqv φ
    (sliceEquivTransportDerivedSheafHomIso U eqv φ K L).hom ≫
        (derivedSheafHomModelIso Y ((sliceEquivTransport U eqv φ).mapDerivedCategoryModelIso eA)
          ((sliceEquivTransport U eqv φ).mapDerivedCategoryModelIso eI)).hom =
      (sliceEquivTransport U eqv φ).mapDerivedCategory.map (derivedSheafHomModelIso X eA eI).hom ≫
        (sliceEquivTransport U eqv φ).mapDerivedCategoryFactors.hom.app
          (sheafHomComplex X A I).obj ≫
        DerivedCategory.Q.map (sliceEquivTransportComplexMap U eqv φ A I) := by
  have := sliceEquivTransport_preservesFiniteLimits U eqv φ
  have := sliceEquivTransport_preservesFiniteColimits U eqv φ
  have := pushforward_preservesFiniteLimitsOfIso (X := X.over U) (Y := Y) eqv φ
  have := pushforward_preservesFiniteColimitsOfIso (X := X.over U) (Y := Y) eqv φ
  have : (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).Additive :=
    SheafOfModules.overFunctor_additive _ _
  have : (sliceEquivPushforward U eqv φ).Additive :=
    pushforward_additive (X := X.over U) (Y := Y) eqv φ
  have : CochainComplex.IsKInjective (show CochainComplex (SheafOfModules.{u}
      (ringSheaf (X.over U).O)) ℤ from restrictComplex X I U) :=
    Stacks.Cohomology.Localization.isKInjective_over X.J (ringSheaf X.O) U I
  have hI : ((pushComplex (X := X.over U) (Y := Y) eqv φ).obj
      (restrictComplex X I U)).IsKInjective :=
    ‹CochainComplex.IsKInjective
      (((sliceEquivTransport U eqv φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)›
  have h1 := derivedHomRestriction_hom_comp_modelIso X U eA eI
  have h2 := siteEquivDerivedSheafHomIso_hom_comp_modelIso (X := X.over U) (Y := Y) eqv φ
    (Stacks.SheafOfModules.InternalHom.psiOfIso eqv φ)
    (Stacks.SheafOfModules.InternalHom.psiOfIso_counit eqv φ)
    (Stacks.SheafOfModules.InternalHom.psiOfIso_unit eqv φ)
    (restrictModelIso X U eA) (restrictModelIso X U eI)
  let P : SheafOfModules.{u} (ringSheaf X.O) ⥤ SheafOfModules.{u} (ringSheaf (X.over U).O) :=
    SheafOfModules.overFunctor.{u} (ringSheaf X.O) U
  have : P.Additive := SheafOfModules.overFunctor_additive _ _
  have : PreservesFiniteLimits P := hl
  have : PreservesFiniteColimits P := hc
  exact transports_comp_modelIso P (sliceEquivPushforward U eqv φ) h1 h2
    (derivedSheafHomModelIso_comp P (sliceEquivPushforward U eqv φ) (hPG := hI) eA eI)

/-! ### A functor equal to the transport

A restriction functor may be equal, by definition, to restriction to an object followed by an
equivalence of ringed sites; the results above are stated here for such a functor. -/

variable (T : SheafOfModules.{u} (ringSheaf X.O) ⥤ SheafOfModules.{u} (ringSheaf Y.O))
  (hT : T = sliceEquivTransport U eqv φ) [T.Additive]

/-- For a functor $T$ equal to `AlgebraicGeometry.RingedSite.sliceEquivTransport`, the map of
complexes $T(\mathcal{H}om^\bullet(A, I)) \to \mathcal{H}om^\bullet(T(A), T(I))$, namely
`sliceEquivTransportComplexMap`. -/
def transportComplexMapOfEq (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj (sheafHomComplex X A I).obj ⟶
      (sheafHomComplex Y ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
        ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).obj := by
  subst hT
  exact sliceEquivTransportComplexMap U eqv φ A I

/-- A section over an object of the slice, as a section of its image under a functor equal to
`AlgebraicGeometry.RingedSite.sliceEquivTransport`. -/
def sectionOfEq (N : SheafOfModules.{u} (ringSheaf X.O)) (W : Y.C) :
    N.val.obj (op (eqv.functor.obj W).left) → (T.obj N).val.obj (op W) :=
  match T, hT with
  | _, rfl => id

/-- On local homogeneous cochains the map `transportComplexMapOfEq` is the identity.  The sections
$s'$, $x'$ and $y'$ are $s$, $x$ and $s(x)$ read through `sectionOfEq`. -/
theorem transportComplexMapOfEq_apply
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (W : Y.C) (n p q : ℤ)
    (hpq : p + n = q)
    (s : ((sheafHomComplex X A I).obj.X n).val.obj (op (eqv.functor.obj W).left))
    {Z : Y.C} (g : Z ⟶ W) (x : (A.X p).val.obj (op (eqv.functor.obj Z).left))
    (s' : (T.obj ((sheafHomComplex X A I).obj.X n)).val.obj (op W))
    (x' : (T.obj (A.X p)).val.obj (op Z)) (y' : (T.obj (I.X q)).val.obj (op Z))
    (hs : sectionOfEq U eqv φ T hT _ W s = s') (hx : sectionOfEq U eqv φ T hT _ Z x = x')
    (hy : sectionOfEq U eqv φ T hT (I.X q) Z (((AddCommGrpCat.Hom.hom
      (((sheafHomComplex X A I).sectionsIso (eqv.functor.obj W).left).hom.f n) s).v
        p q hpq).val.app (op (Over.mk (eqv.functor.map g).left)) x) = y') :
    ((AddCommGrpCat.Hom.hom
      (((sheafHomComplex Y ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
        ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).sectionsIso W).hom.f n)
      (((transportComplexMapOfEq U eqv φ T hT A I).f n).val.app (op W) s')).v p q hpq).val.app
          (op (Over.mk g)) x' = y' := by
  subst hs hx hy hT
  exact sliceEquivTransportComplexMap_apply U eqv φ A I W n p q hpq s g x

variable [PreservesFiniteLimits T] [PreservesFiniteColimits T]

/-- For a functor $T$ equal to `AlgebraicGeometry.RingedSite.sliceEquivTransport`, the isomorphism
$T(R\mathcal{H}om(K, L)) \cong R\mathcal{H}om(T(K), T(L))$. -/
def transportDerivedSheafHomIsoOfEq
    (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    T.mapDerivedCategory.obj (((derivedSheafHomBifunctor X).obj (op K)).obj L) ≅
      ((derivedSheafHomBifunctor Y).obj (op (T.mapDerivedCategory.obj K))).obj
          (T.mapDerivedCategory.obj L) := by
  subst hT
  exact sliceEquivTransportDerivedSheafHomIso U eqv φ K L

/-- For representatives $A$ of $K$ and $I$ of $L$, with $I$ K-injective, the isomorphism
`transportDerivedSheafHomIsoOfEq` is the class of `transportComplexMapOfEq`. -/
theorem transportDerivedSheafHomIsoOfEq_hom_comp_modelIso
    [CochainComplex.IsKInjective ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)] :
    (transportDerivedSheafHomIsoOfEq U eqv φ T hT K L).hom ≫
        (derivedSheafHomModelIso Y (T.mapDerivedCategoryModelIso eA)
          (T.mapDerivedCategoryModelIso eI)).hom =
      T.mapDerivedCategory.map (derivedSheafHomModelIso X eA eI).hom ≫
        T.mapDerivedCategoryFactors.hom.app (sheafHomComplex X A I).obj ≫
          DerivedCategory.Q.map (transportComplexMapOfEq U eqv φ T hT A I) := by
  subst hT
  exact sliceEquivTransportDerivedSheafHomIso_hom_comp_modelIso U eqv φ eA eI

-- Profiled need: without this, comparisons of morphisms built from the two definitions unfold the
-- substitution of `hT` and compare the functors `T` and `sliceEquivTransport` on objects.
attribute [irreducible] transportComplexMapOfEq transportDerivedSheafHomIsoOfEq

end SliceEquivalence

end AlgebraicGeometry.RingedSite
