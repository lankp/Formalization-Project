/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedTensorUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Bifunctor

/-!
# Total complexes of isomorphic bifunctors

An isomorphism `F ≅ G` of bifunctors induces an isomorphism from the total complex of `F(K, L)` to
that of `G(K, L)`, natural in both complexes.

## Main definitions

* `CochainComplex.DerivedTensor.mapBifunctorIso`: the isomorphism of the total complexes.

## Main results

* `CochainComplex.DerivedTensor.ι_mapBifunctorIso_hom`: its value on the summand `F(Kⁱ, Lʲ)`.
* `CochainComplex.DerivedTensor.mapBifunctorIso_hom_naturality`: it is natural.
-/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex.DerivedTensor

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D] {F G : C₁ ⥤ C₂ ⥤ D}
  [F.PreservesZeroMorphisms] [∀ X, (F.obj X).PreservesZeroMorphisms]
  [G.PreservesZeroMorphisms] [∀ X, (G.obj X).PreservesZeroMorphisms]

/-- An isomorphism of bifunctors induces an isomorphism of the double complexes. -/
def mapBifunctorHomologicalComplexIso (e : F ≅ G) (K : CochainComplex C₁ ℤ)
    (L : CochainComplex C₂ ℤ) :
    ((F.mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj K).obj L ≅
      ((G.mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj K).obj L :=
  Hom.isoOfComponents
    (fun i ↦ Hom.isoOfComponents (fun j ↦ (e.app (K.X i)).app (L.X j))
      fun j j' _ ↦ ((e.hom.app (K.X i)).naturality (L.d j j')).symm)
    fun i i' _ ↦ by
      ext j
      exact (congr_app (e.hom.naturality (K.d i i')) (L.X j)).symm

/-- An isomorphism of bifunctors induces an isomorphism of the total complexes. -/
def mapBifunctorIso (e : F ≅ G) (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ)
    [HasMapBifunctor K L F (.up ℤ)] [HasMapBifunctor K L G (.up ℤ)] :
    mapBifunctor K L F (.up ℤ) ≅ mapBifunctor K L G (.up ℤ) :=
  HomologicalComplex₂.total.mapIso (mapBifunctorHomologicalComplexIso e K L) (.up ℤ)

/-- On the summand `F(Kⁱ, Lʲ)` the isomorphism `mapBifunctorIso` is the given one. -/
@[reassoc]
theorem ι_mapBifunctorIso_hom (e : F ≅ G) (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ)
    [HasMapBifunctor K L F (.up ℤ)] [HasMapBifunctor K L G (.up ℤ)]
    (i j n : ℤ) (h : i + j = n) :
    ιMapBifunctor K L F (.up ℤ) i j n h ≫ (mapBifunctorIso e K L).hom.f n =
      (e.hom.app (K.X i)).app (L.X j) ≫ ιMapBifunctor K L G (.up ℤ) i j n h :=
  HomologicalComplex₂.ιTotal_map _ _ (mapBifunctorHomologicalComplexIso e K L).hom (.up ℤ) i j n h

/-- The isomorphism `mapBifunctorIso` is natural in both complexes. -/
theorem mapBifunctorIso_hom_naturality (e : F ≅ G) {K K' : CochainComplex C₁ ℤ}
    {L L' : CochainComplex C₂ ℤ} (f : K ⟶ K') (g : L ⟶ L')
    [HasMapBifunctor K L F (.up ℤ)] [HasMapBifunctor K L G (.up ℤ)]
    [HasMapBifunctor K' L' F (.up ℤ)] [HasMapBifunctor K' L' G (.up ℤ)] :
    mapBifunctorMap f g F (.up ℤ) ≫ (mapBifunctorIso e K' L').hom =
      (mapBifunctorIso e K L).hom ≫ mapBifunctorMap f g G (.up ℤ) := by
  ext n : 1
  apply mapBifunctor.hom_ext
  intro i j h
  simp [ι_mapBifunctorIso_hom, ι_mapBifunctorIso_hom_assoc, ← NatTrans.naturality_assoc]

end CochainComplex.DerivedTensor

end
