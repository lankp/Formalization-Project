/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/RHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Order.Int.ConditionallyCompleteOrder
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohomology of the Hom complex and derived Hom

`Hⁿ(Hom^•(L, M))` is the group of maps `L ⟶ M⟦n⟧` in the homotopy category.  It is the group of
maps in the derived category if `M` is K-injective, or if `L` is a bounded above complex of
projective modules.

## Main definitions

* `homComplexHomologyAddEquiv`: `Hⁿ(Hom^•(L, M)) ≃+ Hom_{K(C)}(L, M⟦n⟧)`.
* `cohomologyClassRHomAddEquivOfIsKInjective`: classes of `Hom^•(L, I)` for `I` K-injective.
* `cohomologyClassRHomAddEquiv`, `homComplexHomologyRHomAddEquiv`: classes and cohomology of
  `Hom^•(P, L)` for `P` bounded above with projective terms.

## Main results

* `quasiIso_homComplex_iff`: when postcomposition is a quasi-isomorphism of Hom complexes.
* `cohomologyClassRHomAddEquiv_naturality_left`, `cohomologyClassRHomAddEquiv_naturality_right`:
  naturality in both variables.

## References

* [Stacks Project, Tag 0A5X](https://stacks.math.columbia.edu/tag/0A5X)
* [Stacks Project, Tag 0A64](https://stacks.math.columbia.edu/tag/0A64)
* [Stacks Project, Tag 0A66](https://stacks.math.columbia.edu/tag/0A66)
-/

@[expose] public section

open CategoryTheory CochainComplex HomComplex

universe v u

/-- The cohomology `Hⁿ(Hom^•(L, M))` is the group of maps `L ⟶ M⟦n⟧` in the homotopy category. -/
@[stacks 0A5X, simps! apply symm_apply]
noncomputable def homComplexHomologyAddEquiv
    {C : Type u} [Category.{v} C] [Preadditive C] (L M : CochainComplex C ℤ) (n : ℤ) :
    (L.HomComplex M).homology n ≃+
      ((HomotopyCategory.quotient C (.up ℤ)).obj L ⟶
        (HomotopyCategory.quotient C (.up ℤ)).obj (M⟦n⟧)) :=
  (homologyAddEquiv L M n).trans
    CohomologyClass.homAddEquiv

section Functoriality

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Precomposition with `f : K' ⟶ K` on cocycles of degree `n`. -/
def cocyclePrecompAddMonoidHom {K K' : CochainComplex C ℤ} (f : K' ⟶ K)
    (L : CochainComplex C ℤ) (n : ℤ) :
    Cocycle K L n →+ Cocycle K' L n where
  toFun z := z.precomp f
  map_zero' := by ext p q hpq; simp
  map_add' z₁ z₂ := by ext p q hpq; simp

/-- Postcomposition with `g : L ⟶ L'` on cocycles of degree `n`. -/
def cocyclePostcompAddMonoidHom (K : CochainComplex C ℤ) {L L' : CochainComplex C ℤ}
    (g : L ⟶ L') (n : ℤ) :
    Cocycle K L n →+ Cocycle K L' n where
  toFun z := z.postcomp g
  map_zero' := by ext p q hpq; simp
  map_add' z₁ z₂ := by ext p q hpq; simp

/-- Precomposition with `f : K' ⟶ K` on cohomology classes of degree `n`. -/
def cohomologyClassPrecomp {K K' : CochainComplex C ℤ} (f : K' ⟶ K) (L : CochainComplex C ℤ)
    (n : ℤ) :
    CohomologyClass K L n →+
      CohomologyClass K' L n :=
  CohomologyClass.descAddMonoidHom
    ((CohomologyClass.mkAddMonoidHom K' L n).comp
      (cocyclePrecompAddMonoidHom f L n)) (by
      rintro z ⟨m, hm, β, hβ⟩
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
        CohomologyClass.mkAddMonoidHom_apply,
        CohomologyClass.mk_eq_zero_iff]
      rw [mem_coboundaries_iff _ m hm]
      exact ⟨(Cochain.ofHom f).comp β (zero_add m), by
        simp [cocyclePrecompAddMonoidHom, δ_ofHom_comp, hβ]⟩)

/-- Postcomposition with `g : L ⟶ L'` on cohomology classes of degree `n`. -/
def cohomologyClassPostcomp (K : CochainComplex C ℤ) {L L' : CochainComplex C ℤ} (g : L ⟶ L')
    (n : ℤ) :
    CohomologyClass K L n →+
      CohomologyClass K L' n :=
  CohomologyClass.descAddMonoidHom
    ((CohomologyClass.mkAddMonoidHom K L' n).comp
      (cocyclePostcompAddMonoidHom K g n)) (by
      rintro z ⟨m, hm, β, hβ⟩
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
        CohomologyClass.mkAddMonoidHom_apply,
        CohomologyClass.mk_eq_zero_iff]
      rw [mem_coboundaries_iff _ m hm]
      exact ⟨β.comp (Cochain.ofHom g) (add_zero m), by
        simp [cocyclePostcompAddMonoidHom, δ_comp_ofHom, hβ]⟩)

/-- Precomposition on the class of a cocycle. -/
@[simp]
lemma cohomologyClassPrecomp_mk {K K' : CochainComplex C ℤ} (f : K' ⟶ K)
    (L : CochainComplex C ℤ) (n : ℤ) (z : Cocycle K L n) :
    cohomologyClassPrecomp f L n (CohomologyClass.mk z) =
      CohomologyClass.mk (z.precomp f) :=
  rfl

/-- Postcomposition on the class of a cocycle. -/
@[simp]
lemma cohomologyClassPostcomp_mk (K : CochainComplex C ℤ) {L L' : CochainComplex C ℤ}
    (g : L ⟶ L') (n : ℤ) (z : Cocycle K L n) :
    cohomologyClassPostcomp K g n (CohomologyClass.mk z) =
      CohomologyClass.mk (z.postcomp g) :=
  rfl

/-- Precomposition on classes is precomposition in the homotopy category. -/
lemma toHom_cohomologyClassPrecomp {K K' L : CochainComplex C ℤ} (f : K' ⟶ K) (n : ℤ)
    (c : CohomologyClass K L n) :
    CohomologyClass.toHom (cohomologyClassPrecomp f L n c) =
      (HomotopyCategory.quotient C (.up ℤ)).map f ≫
        CohomologyClass.toHom c := by
  obtain ⟨z, rfl⟩ := c.mk_surjective
  rw [cohomologyClassPrecomp_mk, CohomologyClass.toHom_mk,
    CohomologyClass.toHom_mk,
    Cocycle.equivHomShift_symm_precomp, Functor.map_comp]

/-- Postcomposition on classes is postcomposition with `g⟦n⟧` in the homotopy category. -/
lemma toHom_cohomologyClassPostcomp {K L L' : CochainComplex C ℤ} (g : L ⟶ L') (n : ℤ)
    (c : CohomologyClass K L n) :
    CohomologyClass.toHom (cohomologyClassPostcomp K g n c) =
      CohomologyClass.toHom c ≫
        (HomotopyCategory.quotient C (.up ℤ)).map (g⟦n⟧') := by
  obtain ⟨z, rfl⟩ := c.mk_surjective
  rw [cohomologyClassPostcomp_mk, CohomologyClass.toHom_mk,
    CohomologyClass.toHom_mk,
    Cocycle.equivHomShift_symm_postcomp, Functor.map_comp]

/-- A map of Hom complexes that is postcomposition with `g : L ⟶ L'` is a quasi-isomorphism if and
only if, for every `n`, postcomposition with `g⟦n⟧` is bijective on the homotopy classes of maps
`K ⟶ L⟦n⟧`. -/
theorem quasiIso_homComplex_iff {K L L' : CochainComplex C ℤ} (g : L ⟶ L')
    (φ : K.HomComplex L ⟶ K.HomComplex L')
    (hφ : ∀ n (z : Cochain K L n), φ.f n z = z.comp (Cochain.ofHom g) (add_zero n)) :
    QuasiIso φ ↔ ∀ n : ℤ, Function.Bijective
      fun h : (HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
        (HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧) ↦
        h ≫ (HomotopyCategory.quotient C (.up ℤ)).map (g⟦n⟧') := by
  rw [quasiIso_iff]
  refine forall_congr' fun n ↦ ?_
  let d : ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor _ (.up ℤ) n).map φ)
      (leftHomologyData K L n) (leftHomologyData K L' n) :=
    { φK := AddCommGrpCat.ofHom (cocyclePostcompAddMonoidHom K g n)
      φH := AddCommGrpCat.ofHom (cohomologyClassPostcomp K g n)
      commi := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun z ↦ (hφ n (z : Cocycle K L n).1).symm
      commf' := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun z ↦ Cocycle.ext <|
        (hφ n _).symm.trans (ConcreteCategory.congr_hom (φ.comm _ n) z).symm
      commπ := rfl }
  rw [quasiIsoAt_iff, d.quasiIso_iff, ConcreteCategory.isIso_iff_bijective,
    ← Function.Bijective.of_comp_iff' (CohomologyClass.toHom_bijective K L' n),
    ← Function.Bijective.of_comp_iff _ (CohomologyClass.toHom_bijective K L n)]
  exact iff_of_eq (congrArg _ (funext (toHom_cohomologyClassPostcomp g n)))
end Functoriality

section Localization

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

/-- The localization `Hom_{K(C)}(X, Y) ⟶ Hom_{D(C)}(X, Y)` as an additive equivalence, where it is
bijective. -/
noncomputable def qhMapAddEquivOfBijective {X Y : HomotopyCategory C (.up ℤ)}
    (h : Function.Bijective (DerivedCategory.Qh.map : (X ⟶ Y) → _)) :
    (X ⟶ Y) ≃+ (DerivedCategory.Qh.obj X ⟶ DerivedCategory.Qh.obj Y) :=
  AddEquiv.ofBijective DerivedCategory.Qh.mapAddHom h

/-- `qhMapAddEquivOfBijective` is the localization on maps. -/
@[simp]
lemma qhMapAddEquivOfBijective_apply {X Y : HomotopyCategory C (.up ℤ)}
    (h : Function.Bijective (DerivedCategory.Qh.map : (X ⟶ Y) → _)) (f : X ⟶ Y) :
    qhMapAddEquivOfBijective h f = DerivedCategory.Qh.map f :=
  rfl

/-- A quasi-isomorphism becomes invertible in the derived category. -/
instance isIso_Qh_map_quotient_map_of_quasiIso {K L : CochainComplex C ℤ} (g : K ⟶ L)
    [QuasiIso g] :
    IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map g)) :=
  Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ)) _
    (by
      rw [HomotopyCategory.quotient_map_mem_quasiIso_iff, HomologicalComplex.mem_quasiIso_iff]
      infer_instance)

/-- For `I` K-injective, the classes of degree `n` of `Hom^•(L, I)` are the maps `L ⟶ I⟦n⟧` in the
derived category [stacks 0A64]. -/
noncomputable def cohomologyClassRHomAddEquivOfIsKInjective (L I : CochainComplex C ℤ)
    [I.IsKInjective] (n : ℤ) :
    CohomologyClass L I n ≃+
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (.up ℤ)).obj L) ⟶
        DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient C (.up ℤ)).obj (I⟦n⟧))) :=
  CohomologyClass.homAddEquiv.trans
    (qhMapAddEquivOfBijective (IsKInjective.Qh_map_bijective _ _))

/-- The map of the derived category that belongs to a class. -/
@[simp]
lemma cohomologyClassRHomAddEquivOfIsKInjective_apply (L I : CochainComplex C ℤ)
    [I.IsKInjective] (n : ℤ) (c : CohomologyClass L I n) :
    cohomologyClassRHomAddEquivOfIsKInjective L I n c =
      DerivedCategory.Qh.map (CohomologyClass.homAddEquiv c) :=
  rfl

end Localization

section Projective

variable {R : Type*} [Ring R] [HasDerivedCategory (ModuleCat R)]

/-- For a bounded above complex `P` of projective modules, the classes of degree `n` of
`Hom^•(P, L)` are the maps `P ⟶ L⟦n⟧` in the derived category. -/
@[stacks 0A66]
noncomputable def cohomologyClassRHomAddEquiv (P L : CochainComplex (ModuleCat R) ℤ) (d n : ℤ)
    [P.IsStrictlyLE d] [∀ i, Projective (P.X i)] :
    CohomologyClass P L n ≃+
      (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient (ModuleCat R) (.up ℤ)).obj P) ⟶
        DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient (ModuleCat R) (.up ℤ)).obj (L⟦n⟧))) :=
  have : P.IsKProjective := isKProjective_of_projective P d
  CohomologyClass.homAddEquiv.trans
    (qhMapAddEquivOfBijective (IsKProjective.Qh_map_bijective P _))

/-- The map of the derived category that belongs to a class. -/
@[simp]
lemma cohomologyClassRHomAddEquiv_apply (P L : CochainComplex (ModuleCat R) ℤ) (d n : ℤ)
    [P.IsStrictlyLE d] [∀ i, Projective (P.X i)]
    (c : CohomologyClass P L n) :
    cohomologyClassRHomAddEquiv P L d n c =
      DerivedCategory.Qh.map (CohomologyClass.homAddEquiv c) :=
  rfl

/-- For a bounded above complex `P` of projective modules, `Hⁿ(Hom^•(P, L))` is the group of maps
`P ⟶ L⟦n⟧` in the derived category. -/
@[stacks 0A66]
noncomputable def homComplexHomologyRHomAddEquiv (P L : CochainComplex (ModuleCat R) ℤ)
    (d n : ℤ) [P.IsStrictlyLE d] [∀ i, Projective (P.X i)] :
    (P.HomComplex L).homology n ≃+
      (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient (ModuleCat R) (.up ℤ)).obj P) ⟶
        DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient (ModuleCat R) (.up ℤ)).obj (L⟦n⟧))) :=
  (homologyAddEquiv P L n).trans
    (cohomologyClassRHomAddEquiv P L d n)

/-- The map of the derived category that belongs to an element of the cohomology. -/
@[simp]
lemma homComplexHomologyRHomAddEquiv_apply (P L : CochainComplex (ModuleCat R) ℤ) (d n : ℤ)
    [P.IsStrictlyLE d] [∀ i, Projective (P.X i)]
    (x : (P.HomComplex L).homology n) :
    homComplexHomologyRHomAddEquiv P L d n x =
      DerivedCategory.Qh.map (homComplexHomologyAddEquiv P L n x) :=
  rfl

/-- `Hom^•(P, L)` represents derived Hom for a bounded above complex `P` of projective modules: the
map from the classes of degree `n` to the maps `P ⟶ L⟦n⟧` in the derived category is bijective. -/
@[stacks 0A66,
  sga "4 XVII 5.5.6.3" "more general",
  sga "4½ Rapport 4.3" "more general",
  sga "5 IIIB 5.7" "partial",
  sga "6 I 7.1.1" "partial"]
theorem homComplex_represents_RHom (P L : CochainComplex (ModuleCat R) ℤ) (d n : ℤ)
    [P.IsStrictlyLE d] [∀ i, Projective (P.X i)] :
    Function.Bijective
      (fun (c : CohomologyClass P L n) =>
        DerivedCategory.Qh.map (CohomologyClass.homAddEquiv c)) :=
  (cohomologyClassRHomAddEquiv P L d n).bijective

/-- The comparison with derived Hom is natural in the source. -/
@[stacks 0A66]
theorem cohomologyClassRHomAddEquiv_naturality_left (P P' L : CochainComplex (ModuleCat R) ℤ)
    (f : P' ⟶ P) (d d' n : ℤ) [P.IsStrictlyLE d] [∀ i, Projective (P.X i)]
    [P'.IsStrictlyLE d'] [∀ i, Projective (P'.X i)]
    (c : CohomologyClass P L n) :
    cohomologyClassRHomAddEquiv P' L d' n (cohomologyClassPrecomp f L n c) =
      DerivedCategory.Qh.map
          ((HomotopyCategory.quotient (ModuleCat R) (.up ℤ)).map f) ≫
        cohomologyClassRHomAddEquiv P L d n c := by
  simp only [cohomologyClassRHomAddEquiv_apply,
    CohomologyClass.homAddEquiv_apply, toHom_cohomologyClassPrecomp,
    Functor.map_comp]

/-- The comparison with derived Hom is natural in the target. -/
@[stacks 0A66]
theorem cohomologyClassRHomAddEquiv_naturality_right (P L L' : CochainComplex (ModuleCat R) ℤ)
    (g : L ⟶ L') (d n : ℤ) [P.IsStrictlyLE d] [∀ i, Projective (P.X i)]
    (c : CohomologyClass P L n) :
    cohomologyClassRHomAddEquiv P L' d n (cohomologyClassPostcomp P g n c) =
      cohomologyClassRHomAddEquiv P L d n c ≫
        DerivedCategory.Qh.map
          ((HomotopyCategory.quotient (ModuleCat R) (.up ℤ)).map (g⟦n⟧')) := by
  simp only [cohomologyClassRHomAddEquiv_apply,
    CohomologyClass.homAddEquiv_apply, toHom_cohomologyClassPostcomp,
    Functor.map_comp]

end Projective
