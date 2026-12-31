/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/DerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.Currying
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution

/-!
# Maps of Hom complexes on cohomology

The cohomology of `Hom^•(K, L)` in degree `n` consists of the homotopy classes of maps
`K ⟶ L⟦n⟧`.  A map of Hom complexes is therefore a quasi-isomorphism if it is bijective on these
classes.

## Main definitions

* `DCAG.DerivedHom.Construction.homClassesMap`: the map on classes that a map of Hom complexes
  induces.

## Main results

* `DCAG.DerivedHom.Construction.homComplex_quasiIso_iff`: the criterion.
* `DCAG.DerivedHom.Construction.precomp_quasiIso_of_isKInjective`: `Hom^•(-, I)` preserves
  quasi-isomorphisms if `I` is K-injective.
* `DCAG.DerivedHom.homComplex_isKInjective_of_kFlat`: `Hom^•(L, I)` is K-injective if `L` is K-flat
  and `I` is K-injective.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CochainComplex HomComplex
open DCAG.HomComplex.TensorHomMap (precomp postcomp)

universe u v

variable {R : Type u} [CommRing R] {K L K' L' : CochainComplex (ModuleCat.{u} R) ℤ}

namespace DCAG.DerivedHom

/-- A map of Hom complexes commutes with the differential of cochains. -/
lemma homComplexMap_δ {K L K' L' : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : HomComplexR R K L ⟶ HomComplexR R K' L') (n m : ℤ) (z : Cochain K L n) :
    δ n m ((f.f n).hom z) = (f.f m).hom (δ n m z) :=
  ConcreteCategory.congr_hom (f.comm n m) z

/-- A map of Hom complexes takes homotopic maps to homotopic maps. -/
lemma nonempty_homotopy_homMap (e : HomComplexR R K L ⟶ HomComplexR R K' L') {g g' : K ⟶ L}
    (h : Homotopy g g') : Nonempty (Homotopy (HomComplex.MonoidalClosed.homMap e g)
      (HomComplex.MonoidalClosed.homMap e g')) := by
  obtain ⟨b, hb⟩ := Cochain.equivHomotopy g g' h
  refine ⟨(Cochain.equivHomotopy _ _).symm ⟨(e.f (-1)).hom b, ?_⟩⟩
  rw [HomComplex.MonoidalClosed.ofHom_homMap, HomComplex.MonoidalClosed.ofHom_homMap, hb,
    homComplexMap_δ e (-1) 0 b]
  exact map_add (e.f 0).hom _ _

/-- A Hom complex from a K-flat complex to a K-injective complex is K-injective: a map
`A ⟶ Hom^•(L, I)` is the transpose of a map `A ⊗ L ⟶ I`. -/
theorem homComplex_isKInjective_of_kFlat (L I : CochainComplex (ModuleCat.{u} R) ℤ) (hL : L.KFlat)
    [I.IsKInjective] : (HomComplexR R L I).IsKInjective where
  nonempty_homotopy_zero {A} f hA := by
    let e := HomComplex.MonoidalClosed.tensorHomEquiv A L I
    have h := nonempty_homotopy_homMap (HomComplex.Currying.curryIso A L I).inv
      ((IsKInjective.homotopyZero (e f) (hL A hA)).trans (IsKInjective.homotopyZero (e 0)
        (hL A hA)).symm)
    exact e.symm_apply_apply f ▸ e.symm_apply_apply 0 ▸ h

namespace Construction

/-- The map on cocycles that a map of Hom complexes induces. -/
def homCocyclesMap (f : HomComplexR R K L ⟶ HomComplexR R K' L') (n : ℤ) :
    Cocycle K L n →+ Cocycle K' L' n where
  toFun z := ⟨(f.f n).hom (z : Cochain K L n), by
    change δ n (n + 1) ((f.f n).hom (z : Cochain K L n)) = 0
    rw [homComplexMap_δ f n (n + 1) (z : Cochain K L n), z.δ_eq_zero]
    exact (f.f (n + 1)).hom.map_zero⟩
  map_zero' := Subtype.ext (f.f n).hom.map_zero
  map_add' x y := Subtype.ext ((f.f n).hom.map_add (x : Cochain K L n) (y : Cochain K L n))

/-- The map on cohomology classes that a map of Hom complexes induces. -/
def homClassesMap (f : HomComplexR R K L ⟶ HomComplexR R K' L') (n : ℤ) :
    CohomologyClass K L n →+ CohomologyClass K' L' n :=
  CohomologyClass.descAddMonoidHom
    ((CohomologyClass.mkAddMonoidHom K' L' n).comp (homCocyclesMap f n)) (by
      rintro z ⟨m, hm, b, hb⟩
      change CohomologyClass.mk (homCocyclesMap f n z) = 0
      rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ m hm]
      refine ⟨(f.f m).hom b, ?_⟩
      change δ m n ((f.f m).hom b) = (f.f n).hom (z : Cochain K L n)
      rw [homComplexMap_δ f m n b, hb])

/-- `homCocyclesMap` and `homClassesMap` give the map that a map of Hom complexes induces on
homology. -/
def homLeftHomologyMapData (f : HomComplexR R K L ⟶ HomComplexR R K' L') (n : ℤ) :
    ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor AddCommGrpCat (.up ℤ) n).map
        (((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex (.up ℤ)).map f))
      (leftHomologyData K L n) (leftHomologyData K' L' n) where
  φK := AddCommGrpCat.ofHom (homCocyclesMap f n)
  φH := AddCommGrpCat.ofHom (homClassesMap f n)
  commi := by ext z; rfl
  commf' := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun z ↦ Cocycle.ext
    (homComplexMap_δ f _ n z).symm
  commπ := by ext z; rfl

/-- Postcomposition takes the class of `z` to the class of `z.postcomp f`. -/
lemma homClassesMap_postcomp (f : L ⟶ L') (n : ℤ) (z : Cocycle K L n) :
    homClassesMap (postcomp R K L L' f) n (CohomologyClass.mk z) =
      CohomologyClass.mk (z.postcomp f) := rfl

/-- Postcomposition with `f`, on classes of maps `K ⟶ L⟦n⟧`, is composition with `f⟦n⟧`. -/
lemma homClassesMap_postcomp_toHom (f : L ⟶ L') (n : ℤ) (z : CohomologyClass K L n) :
    CohomologyClass.toHom (homClassesMap (postcomp R K L L' f) n z) =
      CohomologyClass.toHom z ≫ (HomotopyCategory.quotient _ _).map (f⟦n⟧') :=
  toHom_cohomologyClassPostcomp f n z

/-- A map of Hom complexes is a quasi-isomorphism if and only if it is bijective on cohomology
classes in every degree. -/
lemma homComplex_quasiIso_iff (f : HomComplexR R K L ⟶ HomComplexR R K' L') :
    QuasiIso f ↔ ∀ n, Function.Bijective (homClassesMap f n) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology f
    (forget₂ (ModuleCat R) AddCommGrpCat), quasiIso_iff]
  refine forall_congr' fun n ↦ ?_
  rw [quasiIsoAt_iff, (homLeftHomologyMapData f n).quasiIso_iff,
    ConcreteCategory.isIso_iff_bijective]
  rfl

variable {I : CochainComplex (ModuleCat.{u} R) ℤ}

/-- Precomposition with a quasi-isomorphism is a quasi-isomorphism of Hom complexes, if the target
is K-injective. -/
lemma precomp_quasiIso_of_isKInjective (f : K' ⟶ K) [QuasiIso f] [I.IsKInjective] :
    QuasiIso (precomp R K' K I f) := by
  rw [homComplex_quasiIso_iff]
  intro n
  have hI := IsKInjective.rightOrthogonal (I⟦n⟧)
  rw [← ObjectProperty.isLocal_trW, ← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at hI
  refine (Function.Bijective.of_comp_iff' (CohomologyClass.toHom_bijective K' I n) _).1 ?_
  rw [show CohomologyClass.toHom ∘ homClassesMap (precomp R K' K I f) n = _ from
    funext (toHom_cohomologyClassPrecomp (L := I) f n)]
  exact (hI _ ((HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 ‹QuasiIso f›)).comp
    (CohomologyClass.toHom_bijective K I n)

/-- Postcomposition with a homotopy equivalence is a quasi-isomorphism of Hom complexes. -/
lemma postcomp_quasiIso_of_homotopyEquivalence (f : L ⟶ L')
    (hf : HomologicalComplex.homotopyEquivalences (ModuleCat.{u} R) (.up ℤ) f) :
    QuasiIso (postcomp R K L L' f) := by
  rw [homComplex_quasiIso_iff]
  intro n
  have : IsIso ((HomotopyCategory.quotient _ _).map f) :=
    Localization.inverts (HomotopyCategory.quotient _ _)
      (HomologicalComplex.homotopyEquivalences (ModuleCat.{u} R) (.up ℤ)) f hf
  have : IsIso ((HomotopyCategory.quotient _ _).map (f⟦n⟧')) :=
    (NatIso.isIso_map_iff ((HomotopyCategory.quotient _ _).commShiftIso n) f).2
      (inferInstanceAs (IsIso (((HomotopyCategory.quotient _ _).map f)⟦n⟧')))
  refine (Function.Bijective.of_comp_iff' (CohomologyClass.toHom_bijective K L' n) _).1 ?_
  rw [show CohomologyClass.toHom ∘ _ = _ from funext (homClassesMap_postcomp_toHom f n)]
  exact ((asIso ((HomotopyCategory.quotient _ _).map (f⟦n⟧'))).homToEquiv.bijective).comp
    (CohomologyClass.toHom_bijective K L n)

end Construction

end DCAG.DerivedHom

end
