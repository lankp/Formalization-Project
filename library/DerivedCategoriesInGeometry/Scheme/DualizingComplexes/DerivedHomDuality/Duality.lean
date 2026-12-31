/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomDuality/Duality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.Homothety

/-!
# Duality for a dualizing complex

Let `ω` be a dualizing complex over a Noetherian ring `A`. The functor `RHom(-, ω)` is an
anti-equivalence of the category of objects of `D(A)` with finite cohomology with itself, and
likewise for the bounded objects.

## Main definitions

* `Dualizing.derivedBiduality`: the natural transformation `K ⟶ RHom(RHom(K, ω), ω)`.
* `Dualizing.CoherentDerivedCategory`, `Dualizing.BoundedCoherentDerivedCategory`: the objects of
  `D(A)` with finite cohomology, and the bounded ones.
* `Dualizing.coherentDualizingDerivedHomFunctor`,
  `Dualizing.boundedCoherentDualizingDerivedHomFunctor`: the functor `RHom(-, ω)` on these.

## Main results

* `Dualizing.isEquivalence_of_opOpNatIso`: a contravariant functor whose square is isomorphic to the
  identity is an equivalence.
* `Dualizing.dualizingDerivedHom_biduality_isIso`: biduality is an isomorphism on objects with
  finite cohomology.
* `Dualizing.coherentDualizingDerivedHom_isEquivalence`,
  `Dualizing.boundedCoherentDualizingDerivedHom_isEquivalence`: the anti-equivalences.

## References

* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Dualizing

open DCAG.DerivedHom

/-! ### Contravariant functors whose square is the identity -/

section OpOp

universe v₀ u₀

variable {C : Type u₀} [Category.{v₀} C]

/-- A contravariant functor whose square is isomorphic to the identity is faithful. -/
theorem faithful_of_opOpNatIso (F : Cᵒᵖ ⥤ C)
    (η : Functor.id C ≅ opOp C ⋙ F.op ⋙ F) : F.Faithful where
  map_injective {X X'} f g hfg := by
    have h2 : f.unop ≫ η.hom.app X.unop = η.hom.app X'.unop ≫ F.map (F.map f).op :=
      η.hom.naturality f.unop
    have h3 : g.unop ≫ η.hom.app X.unop = η.hom.app X'.unop ≫ F.map (F.map g).op :=
      η.hom.naturality g.unop
    rw [hfg, ← h3] at h2
    exact Quiver.Hom.unop_inj ((cancel_mono (η.hom.app X.unop)).1 h2)

/-- A contravariant functor whose square is isomorphic to the identity is essentially surjective. -/
theorem essSurj_of_opOpNatIso (F : Cᵒᵖ ⥤ C)
    (η : Functor.id C ≅ opOp C ⋙ F.op ⋙ F) : F.EssSurj where
  mem_essImage Y := ⟨Opposite.op (F.obj (Opposite.op Y)), ⟨(η.app Y).symm⟩⟩

/-- A contravariant functor whose square is isomorphic to the identity is full. -/
theorem full_of_opOpNatIso (F : Cᵒᵖ ⥤ C)
    (η : Functor.id C ≅ opOp C ⋙ F.op ⋙ F) : F.Full where
  map_surjective {X X'} g := by
    have := faithful_of_opOpNatIso F η
    refine ⟨(η.hom.app X'.unop ≫ F.map g.op ≫ η.inv.app X.unop).op, ?_⟩
    have h2 : (η.hom.app X'.unop ≫ F.map g.op ≫ η.inv.app X.unop) ≫ η.hom.app X.unop =
        η.hom.app X'.unop ≫
          F.map (F.map (η.hom.app X'.unop ≫ F.map g.op ≫ η.inv.app X.unop).op).op :=
      η.hom.naturality _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app] at h2
    simp only [Functor.comp_obj, Functor.op_obj, Functor.id_obj, opOp_obj, Opposite.unop_op,
      Opposite.op_unop, Category.comp_id] at h2
    exact (Quiver.Hom.op_inj (F.map_injective ((cancel_epi (η.hom.app X'.unop)).1 h2))).symm

/-- A contravariant functor whose square is isomorphic to the identity is an equivalence. -/
theorem isEquivalence_of_opOpNatIso (F : Cᵒᵖ ⥤ C)
    (η : Functor.id C ≅ opOp C ⋙ F.op ⋙ F) : F.IsEquivalence :=
  ⟨faithful_of_opOpNatIso F η, full_of_opOpNatIso F η, essSurj_of_opOpNatIso F η⟩

end OpOp

section AbstractNaturality

universe u₁ v₁ w₁

variable {R : Type u₁} [CommRing R] [HasDerivedCategory.{w₁} (ModuleCat.{v₁} R)]
    (d : DerivedHomAdjunction R)

/-- The morphism `K ⟶ RHom(RHom(K, ω), ω)` is natural in `K`. -/
theorem bidualityMor_naturality (ω : DerivedCategory (ModuleCat.{v₁} R))
    {K K' : DerivedCategory (ModuleCat.{v₁} R)} (f : K ⟶ K') :
    f ≫ bidualityMor d ω K' =
      bidualityMor d ω K ≫
        d.hom.map (((d.hom.map ((f.op, 𝟙 ω) :
          (Opposite.op K', ω) ⟶ (Opposite.op K, ω))).op, 𝟙 ω) :
          (Opposite.op (d.hom.obj (Opposite.op K, ω)), ω) ⟶
            (Opposite.op (d.hom.obj (Opposite.op K', ω)), ω)) := by
  apply (d.homEquiv K (d.hom.obj (Opposite.op K', ω)) ω).injective
  rw [d.homEquiv_naturality_left, d.homEquiv_dinaturality]
  simp only [bidualityMor, AddEquiv.apply_symm_apply]
  rw [d.tensorSwap_naturality_assoc, d.tensorSwap_naturality_assoc,
    d.evaluation_naturality_left]

end AbstractNaturality

/-! ### Objects with finite cohomology -/

section Duality

universe u v

attribute [local instance 5000] HasDerivedCategory.standard

variable (A : Type u) [CommRing A]

/-- The morphisms `K ⟶ RHom(RHom(K, ω), ω)` as a natural transformation. -/
@[stacks 0A7C "canonical biduality morphism"]
def derivedBiduality (ω : DerivedCategory (ModuleCat.{max u v} A)) :
    Functor.id (DerivedCategory (ModuleCat.{max u v} A)) ⟶
      opOp (DerivedCategory (ModuleCat.{max u v} A)) ⋙
        (dualizingDerivedHomFunctor.{u, v} A ω).op ⋙
          dualizingDerivedHomFunctor.{u, v} A ω where
  app K := dualizingBidualityMor.{u, v} A ω K
  naturality {_K _K'} f := bidualityMor_naturality _ ω f

/-- The category of objects of `D(A)` with finite cohomology. It is reducible so that the instances
of a full subcategory apply. -/
abbrev CoherentDerivedCategory :=
  ObjectProperty.FullSubcategory
    (fun K : DerivedCategory (ModuleCat.{max u v} A) ↦ ∀ i : ℤ,
      Module.Finite A
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj K))

/-- The category of bounded objects of `D(A)` with finite cohomology. It is reducible so that the
instances of a full subcategory apply. -/
abbrev BoundedCoherentDerivedCategory :=
  ObjectProperty.FullSubcategory
    (fun K : DerivedCategory (ModuleCat.{max u v} A) ↦
      (∀ i : ℤ, Module.Finite A
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj K)) ∧
      (DerivedCategory.TStructure.t).bounded K)

variable [IsNoetherianRing A]

/-- The functor `RHom(-, ω)` on objects with finite cohomology. -/
def coherentDualizingDerivedHomFunctor
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω) :
    (CoherentDerivedCategory.{u, v} A)ᵒᵖ ⥤ CoherentDerivedCategory.{u, v} A where
  obj K := ⟨(dualizingDerivedHomFunctor.{u, v} A ω).obj (Opposite.op K.unop.obj),
    dualizingDerivedHom_finiteCohomology.{u, v} A ω hω K.unop.obj K.unop.property⟩
  map f := ⟨(dualizingDerivedHomFunctor.{u, v} A ω).map ((ObjectProperty.ι _).map f.unop).op⟩
  map_id X := by
    ext
    dsimp
    exact (dualizingDerivedHomFunctor.{u, v} A ω).map_id _
  map_comp f g := by
    ext
    dsimp
    exact (dualizingDerivedHomFunctor.{u, v} A ω).map_comp _ _

/-- The morphisms `K ⟶ RHom(RHom(K, ω), ω)` for objects with finite cohomology. -/
def coherentDerivedBiduality
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω) :
    Functor.id (CoherentDerivedCategory.{u, v} A) ⟶
      opOp (CoherentDerivedCategory.{u, v} A) ⋙
        (coherentDualizingDerivedHomFunctor.{u, v} A ω hω).op ⋙
          coherentDualizingDerivedHomFunctor.{u, v} A ω hω where
  app K := ⟨(derivedBiduality.{u, v} A ω).app K.obj⟩
  naturality {_K _L} f := by
    ext
    exact (derivedBiduality.{u, v} A ω).naturality f.hom

/-- A morphism of a full subcategory is an isomorphism if it is one in the category. -/
private theorem isIso_homMk_of_isIso {C : Type*} [Category C] {P : ObjectProperty C}
    {X Y : P.FullSubcategory} (f : X.obj ⟶ Y.obj) (h : IsIso f) : IsIso (ObjectProperty.homMk f) :=
  ⟨⟨ObjectProperty.homMk (inv f), by ext; simp, by ext; simp⟩⟩

/-- The morphism `K ⟶ RHom(RHom(K, ω), ω)` is an isomorphism for objects with finite cohomology. -/
@[stacks 0A7C "canonical biduality"]
theorem dualizingDerivedHom_biduality_isIso
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω) :
    IsIso (coherentDerivedBiduality.{u, v} A ω hω) := by
  have happ (K) : IsIso ((coherentDerivedBiduality.{u, v} A ω hω).app K) := by
    have := isIso_dualizingBidualityMor_of_finiteCohomology.{u, v} A ω K.obj hω K.property
    exact isIso_homMk_of_isIso _ this
  exact NatIso.isIso_of_isIso_app _

/-- The natural isomorphism `K ≅ RHom(RHom(K, ω), ω)` on objects with finite cohomology. -/
def coherentDerivedBidualityIso
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω) :
    Functor.id (CoherentDerivedCategory.{u, v} A) ≅
      opOp (CoherentDerivedCategory.{u, v} A) ⋙
        (coherentDualizingDerivedHomFunctor.{u, v} A ω hω).op ⋙
          coherentDualizingDerivedHomFunctor.{u, v} A ω hω :=
  have := dualizingDerivedHom_biduality_isIso.{u, v} A ω hω
  asIso (coherentDerivedBiduality.{u, v} A ω hω)

/-- The functor `RHom(-, ω)` is an anti-equivalence on objects with finite cohomology. -/
@[stacks 0A7C "the anti-equivalence on coherent objects", sga "5 I App.7.3" "affine case"]
theorem coherentDualizingDerivedHom_isEquivalence
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω) :
    (coherentDualizingDerivedHomFunctor.{u, v} A ω hω).IsEquivalence :=
  isEquivalence_of_opOpNatIso _ (coherentDerivedBidualityIso.{u, v} A ω hω)

/-! ### Bounded objects -/

/-- The functor `RHom(-, ω)` on bounded objects with finite cohomology. -/
def boundedCoherentDualizingDerivedHomFunctor
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω) :
    (BoundedCoherentDerivedCategory.{u, v} A)ᵒᵖ ⥤ BoundedCoherentDerivedCategory.{u, v} A where
  obj K := ⟨(dualizingDerivedHomFunctor.{u, v} A ω).obj (Opposite.op K.unop.obj),
    dualizingDerivedHom_finiteCohomology.{u, v} A ω hω K.unop.obj K.unop.property.1,
    dualizingDerivedHom_bounded.{u, v} A ω hω K.unop.obj K.unop.property.1
      K.unop.property.2⟩
  map f := ⟨(dualizingDerivedHomFunctor.{u, v} A ω).map ((ObjectProperty.ι _).map f.unop).op⟩
  map_id X := by
    ext
    dsimp
    exact (dualizingDerivedHomFunctor.{u, v} A ω).map_id _
  map_comp f g := by
    ext
    dsimp
    exact (dualizingDerivedHomFunctor.{u, v} A ω).map_comp _ _

/-- The morphisms `K ⟶ RHom(RHom(K, ω), ω)` for bounded objects with finite cohomology. -/
def boundedCoherentDerivedBiduality
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω) :
    Functor.id (BoundedCoherentDerivedCategory.{u, v} A) ⟶
      opOp (BoundedCoherentDerivedCategory.{u, v} A) ⋙
        (boundedCoherentDualizingDerivedHomFunctor.{u, v} A ω hω).op ⋙
          boundedCoherentDualizingDerivedHomFunctor.{u, v} A ω hω where
  app K := ⟨(derivedBiduality.{u, v} A ω).app K.obj⟩
  naturality {_K _L} f := by
    ext
    exact (derivedBiduality.{u, v} A ω).naturality f.hom

/-- The morphism `K ⟶ RHom(RHom(K, ω), ω)` is an isomorphism for bounded objects with finite
cohomology. -/
theorem boundedCoherentDerivedBiduality_isIso
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω) :
    IsIso (boundedCoherentDerivedBiduality.{u, v} A ω hω) := by
  have happ (K) : IsIso ((boundedCoherentDerivedBiduality.{u, v} A ω hω).app K) := by
    have := isIso_dualizingBidualityMor_of_finiteCohomology.{u, v} A ω K.obj hω K.property.1
    exact isIso_homMk_of_isIso _ this
  exact NatIso.isIso_of_isIso_app _

/-- The natural isomorphism `K ≅ RHom(RHom(K, ω), ω)` on bounded objects with finite cohomology. -/
def boundedCoherentDerivedBidualityIso
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω) :
    Functor.id (BoundedCoherentDerivedCategory.{u, v} A) ≅
      opOp (BoundedCoherentDerivedCategory.{u, v} A) ⋙
        (boundedCoherentDualizingDerivedHomFunctor.{u, v} A ω hω).op ⋙
          boundedCoherentDualizingDerivedHomFunctor.{u, v} A ω hω :=
  have := boundedCoherentDerivedBiduality_isIso.{u, v} A ω hω
  asIso (boundedCoherentDerivedBiduality.{u, v} A ω hω)

/-- The functor `RHom(-, ω)` is an anti-equivalence on bounded objects with finite cohomology. -/
@[stacks 0A7C "the bounded anti-equivalence", sga "5 I App.7.3" "affine case"]
theorem boundedCoherentDualizingDerivedHom_isEquivalence
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω) :
    (boundedCoherentDualizingDerivedHomFunctor.{u, v} A ω hω).IsEquivalence :=
  isEquivalence_of_opOpNatIso _ (boundedCoherentDerivedBidualityIso.{u, v} A ω hω)

end Duality

end Dualizing

end
