/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategory/HomComplexQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-!
# The Hom complex and quasi-isomorphisms

Morphisms `f : K' ⟶ K` and `g : I' ⟶ I` of cochain complexes in an abelian category induce a
morphism `Hom(K, I') ⟶ Hom(K', I)` of Hom complexes. It is a quasi-isomorphism if `f` and `g` are
and `I` and `I'` are K-injective.

## Main definitions

* `CochainComplex.HomComplex.homComplexMap`: the morphism of Hom complexes.
* `CochainComplex.HomComplex.cohomologyClassMap`: the map on cohomology classes.

## Main results

* `CochainComplex.HomComplex.cohomologyClassMap_bijective`: the statement on cohomology classes.
* `CochainComplex.HomComplex.homComplexMap_quasiIso`: the statement on Hom complexes.
-/

@[expose] public section

open CategoryTheory Limits HomotopyCategory

universe v u

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {K' K I' I : CochainComplex C ℤ}
  (f : K' ⟶ K) (g : I' ⟶ I)

/-- The additive map `z ↦ f ≫ z ≫ g` on cochains of degree `n`. -/
def cochainMap (n : ℤ) : Cochain K I' n →+ Cochain K' I n where
  toFun z := (Cochain.ofHom f).comp (z.comp (Cochain.ofHom g) (add_zero n)) (zero_add n)
  map_zero' := by simp
  map_add' z z' := by simp [Cochain.comp_add]

/-- The components of `cochainMap f g n z` are those of `z` between components of `f` and `g`. -/
lemma cochainMap_v (n p q : ℤ) (hpq : p + n = q) (z : Cochain K I' n) :
    (cochainMap f g n z).v p q hpq = f.f p ≫ z.v p q hpq ≫ g.f q := by
  simp [cochainMap, Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v]

/-- The morphism `Hom(K, I') ⟶ Hom(K', I)`, `z ↦ f ≫ z ≫ g`, of Hom complexes. -/
def homComplexMap : K.HomComplex I' ⟶ K'.HomComplex I where
  f n := AddCommGrpCat.ofHom (cochainMap f g n)
  comm' n m _ := by
    ext z
    change δ n m ((Cochain.ofHom f).comp
        ((z : Cochain K I' n).comp (Cochain.ofHom g) (add_zero n)) (zero_add n)) =
      (Cochain.ofHom f).comp ((δ n m z).comp (Cochain.ofHom g) (add_zero m)) (zero_add m)
    rw [δ_ofHom_comp, δ_comp_ofHom (z₁ := (z : Cochain K I' n)) (f := g) (m := m)]

/-- In degree `n` the morphism `homComplexMap f g` is `cochainMap f g n`. -/
@[simp]
lemma homComplexMap_f_apply (n : ℤ) (z : Cochain K I' n) :
    AddCommGrpCat.Hom.hom ((homComplexMap f g).f n) z = cochainMap f g n z := rfl

/-- The maps `cochainMap f g` commute with the differential. -/
lemma cochainMap_δ (n m : ℤ) (z : Cochain K I' n) :
    cochainMap f g m (δ n m z) = δ n m (cochainMap f g n z) :=
  (ConcreteCategory.congr_hom ((homComplexMap f g).comm n m) z).symm

/-- The map `z ↦ f ≫ z ≫ g` on cocycles of degree `n`. -/
def cocycleMap (n : ℤ) : Cocycle K I' n →+ Cocycle K' I n where
  toFun z := (z.postcomp g).precomp f
  map_zero' := by ext; simp
  map_add' z z' := by ext; simp [Cochain.comp_add]

/-- The map `z ↦ f ≫ z ≫ g` on cohomology classes of degree `n`. -/
def cohomologyClassMap (n : ℤ) : CohomologyClass K I' n →+ CohomologyClass K' I n :=
  CohomologyClass.descAddMonoidHom
    ((CohomologyClass.mkAddMonoidHom K' I n).comp (cocycleMap f g n)) (by
      intro z hz
      change CohomologyClass.mk (cocycleMap f g n z) = 0
      rw [CohomologyClass.mk_eq_zero_iff]
      obtain ⟨m, hm, β, hβ⟩ := hz
      refine ⟨m, hm, cochainMap f g m β, ?_⟩
      change δ m n (cochainMap f g m β) = cochainMap f g n (z : Cochain K I' n)
      rw [← cochainMap_δ f g m n β, hβ])

/-- Composition with a quasi-isomorphism is bijective on homotopy classes of morphisms to a
K-injective complex. -/
private lemma bijective_quotient_map_comp [QuasiIso f] (L : CochainComplex C ℤ) [L.IsKInjective] :
    Function.Bijective (fun x : (quotient C (.up ℤ)).obj K ⟶ (quotient C (.up ℤ)).obj L ↦
      (quotient C (.up ℤ)).map f ≫ x) := by
  have hL := CochainComplex.IsKInjective.rightOrthogonal L
  rw [← ObjectProperty.isLocal_trW, ← quasiIso_eq_trW_subcategoryAcyclic] at hL
  exact hL _ ((quotient_map_mem_quasiIso_iff f).2 ‹_›)

/-- The shifts of a quasi-isomorphism of K-injective complexes are isomorphisms in the homotopy
category. -/
private lemma isIso_quotient_map_shift [QuasiIso g] [I'.IsKInjective] [I.IsKInjective] (n : ℤ) :
    IsIso ((quotient C (.up ℤ)).map (g⟦n⟧')) :=
  (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences _).2
    ((CochainComplex.IsKInjective.quasiIso_iff (g⟦n⟧')).1 inferInstance)

/-- The map on cohomology classes is `x ↦ f ≫ x ≫ g` on homotopy classes of morphisms
`K ⟶ I'⟦n⟧`. -/
private lemma homAddEquiv_cohomologyClassMap (n : ℤ) (x : CohomologyClass K I' n) :
    CohomologyClass.homAddEquiv (cohomologyClassMap f g n x) =
      (quotient C (.up ℤ)).map f ≫ CohomologyClass.homAddEquiv x ≫
        (quotient C (.up ℤ)).map (g⟦n⟧') := by
  obtain ⟨z, rfl⟩ := CohomologyClass.mk_surjective x
  change (quotient C (.up ℤ)).map (Cocycle.equivHomShift.symm ((z.postcomp g).precomp f)) =
    (quotient C (.up ℤ)).map f ≫ (quotient C (.up ℤ)).map (Cocycle.equivHomShift.symm z) ≫ _
  rw [Cocycle.equivHomShift_symm_precomp, Cocycle.equivHomShift_symm_postcomp, Functor.map_comp,
    Functor.map_comp]

/-- The map on cohomology classes is bijective if `f` and `g` are quasi-isomorphisms and `I` and
`I'` are K-injective. -/
lemma cohomologyClassMap_bijective [QuasiIso f] [QuasiIso g] [I'.IsKInjective] [I.IsKInjective]
    (n : ℤ) : Function.Bijective (cohomologyClassMap f g n) := by
  have := isIso_quotient_map_shift g n
  have h : Function.Bijective (fun x : (quotient C (.up ℤ)).obj K ⟶
      (quotient C (.up ℤ)).obj (I'⟦n⟧) ↦
        (quotient C (.up ℤ)).map f ≫ x ≫ (quotient C (.up ℤ)).map (g⟦n⟧')) := by
    simpa only [Function.comp_def, Category.assoc, Iso.homToEquiv_apply, asIso_hom] using
      ((asIso ((quotient C (.up ℤ)).map (g⟦n⟧'))).homToEquiv
        (Z := (quotient C (.up ℤ)).obj K')).bijective.comp (bijective_quotient_map_comp f (I'⟦n⟧))
  refine (Function.Bijective.of_comp_iff' CohomologyClass.homAddEquiv.bijective _).1 ?_
  rw [show CohomologyClass.homAddEquiv ∘ cohomologyClassMap f g n = _ from
    funext (homAddEquiv_cohomologyClassMap f g n)]
  exact h.comp CohomologyClass.homAddEquiv.bijective

/-- The map on cohomology classes is that of `homComplexMap f g` on the left homology data given by
cocycles and cohomology classes. -/
noncomputable def homComplexMapLeftHomologyMapData (n : ℤ) :
    ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor AddCommGrpCat (ComplexShape.up ℤ) n).map
        (homComplexMap f g))
      (leftHomologyData K I' n) (leftHomologyData K' I n) where
  φK := AddCommGrpCat.ofHom (cocycleMap f g n)
  φH := AddCommGrpCat.ofHom (cohomologyClassMap f g n)
  commi := by ext z; rfl
  commf' := by
    ext z
    exact Cocycle.ext (ConcreteCategory.congr_hom ((homComplexMap f g).comm _ _) z).symm
  commπ := by ext z; rfl

/-- The morphism `Hom(K, I') ⟶ Hom(K', I)` is a quasi-isomorphism if `f` and `g` are and `I` and
`I'` are K-injective. -/
theorem homComplexMap_quasiIso [QuasiIso f] [QuasiIso g] [I'.IsKInjective] [I.IsKInjective] :
    QuasiIso (homComplexMap f g) := by
  refine (quasiIso_iff _).2 fun n ↦ ?_
  rw [quasiIsoAt_iff, (homComplexMapLeftHomologyMapData f g n).quasiIso_iff]
  exact (ConcreteCategory.isIso_iff_bijective _).2 (cohomologyClassMap_bijective f g n)

end CochainComplex.HomComplex

end
