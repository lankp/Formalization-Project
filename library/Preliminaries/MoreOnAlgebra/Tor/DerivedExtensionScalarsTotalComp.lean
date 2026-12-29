/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedExtensionScalarsTotalComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars

@[expose] public noncomputable section

/-!
# Functoriality of derived extension of scalars in the ring

Derived extension of scalars along a homomorphism of commutative rings is a pseudofunctor from
rings to derived categories of modules: for `f : A →+* B` and `g : B →+* C` the composite
`- ⊗ᴸ_A B ⊗ᴸ_B C` is canonically isomorphic to `- ⊗ᴸ_A C`, the identity homomorphism induces the
identity functor, and these isomorphisms satisfy the cocycle condition and the two unit laws.

The comparison isomorphisms are constructed by uniqueness of maps into a total left derived
functor, and are isomorphisms because all three comparison maps are isomorphisms on a K-flat
complex and extension of scalars preserves K-flatness. The cocycle condition and the right unit
law hold because both sides are maps into the total left derived functor of one and the same
degreewise extension of scalars, so it suffices to compare them after restricting along the
localization functor, where they become composites of comparison maps and of the underived
coherence isomorphisms of `ModuleCat.extendScalars`; the left unit law then follows formally.

## Main definitions

* `CochainComplex.DerivedExtensionScalars.extensionOfScalarsComplexComp` and
  `CochainComplex.DerivedExtensionScalars.extensionOfScalarsComplexId`: the scalar-tower
  composition and the unit isomorphism for degreewise extension of scalars on complexes,
  followed by localization.
* `CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsComp`: the composition
  isomorphism `(- ⊗ᴸ_A B) ⋙ (- ⊗ᴸ_B C) ≅ - ⊗ᴸ_A C` of unbounded derived extension-of-scalars
  functors.
* `CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsId`: the unit isomorphism
  identifying derived extension of scalars along the identity with the identity functor.

## Implementation notes

The two derived categories are instance arguments throughout, as they are in
`Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars`: `HasDerivedCategory` carries the
localized
category as data, so a statement proved at one model says nothing about another, and consumers
work at locally small models. A composition isomorphism therefore takes three free model
binders, one for each of the three rings involved, and the cocycle condition takes four.

## References

* [The Stacks Project, Tag 06Y5](https://stacks.math.columbia.edu/tag/06Y5)
-/

open CategoryTheory

universe u v wA wB wC wD

namespace CochainComplex.DerivedExtensionScalars

variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- The scalar-tower isomorphism for degreewise extension of scalars on cochain complexes,
followed by the localization functor to the derived category. -/
public def extensionOfScalarsComplexComp
    [HasDerivedCategory.{wC} (ModuleCat.{max u v} C)] (f : A →+* B) (g : B →+* C) :
    extensionOfScalarsComplex.{u, u, v} (g.comp f) ≅
      (ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
        extensionOfScalarsComplex.{u, u, v} g :=
  Functor.isoWhiskerRight
    (NatIso.mapHomologicalComplex
      (ModuleCat.extendScalarsComp.{u, max u v} f g) (ComplexShape.up ℤ))
    DerivedCategory.Q

/-- Degreewise extension of scalars along the identity homomorphism, followed by localization,
is the localization functor. -/
public def extensionOfScalarsComplexId (R : Type u) [CommRing R]
    [HasDerivedCategory.{wA} (ModuleCat.{max u v} R)] :
    extensionOfScalarsComplexGeneral.{u, v, u} (RingHom.id R) ≅
      DerivedCategory.Q (C := ModuleCat.{max u v} R) :=
  Functor.isoWhiskerRight
    (NatIso.mapHomologicalComplex
      (ModuleCat.extendScalarsId.{u, max u v} R) (ComplexShape.up ℤ))
    DerivedCategory.Q

section Comp

variable [HasDerivedCategory.{wA} (ModuleCat.{max u v} A)]
  [HasDerivedCategory.{wB} (ModuleCat.{max u v} B)]
  [HasDerivedCategory.{wC} (ModuleCat.{max u v} C)]

/-- The comparison from the composite of two derived extension-of-scalars functors to
degreewise extension of scalars along the composite ring homomorphism. -/
private def compComparison (f : A →+* B) (g : B →+* C) :
    DerivedCategory.Q ⋙ ((totalDerivedExtensionScalars.{u, u, v} f).functor ⋙
      (totalDerivedExtensionScalars.{u, u, v} g).functor) ⟶
        extensionOfScalarsComplexGeneral.{u, v, u} (g.comp f) :=
  Functor.whiskerRight (totalDerivedExtensionScalars.{u, u, v} f).comparison
      (totalDerivedExtensionScalars.{u, u, v} g).functor ≫
    Functor.whiskerLeft ((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex
        (ComplexShape.up ℤ))
      (totalDerivedExtensionScalars.{u, u, v} g).comparison ≫
    (extensionOfScalarsComplexComp.{u, v, wC} f g).inv

/-- The value of the composite comparison on a complex. -/
private lemma compComparison_app (f : A →+* B) (g : B →+* C)
    (P : CochainComplex (ModuleCat.{max u v} A) ℤ) :
    (compComparison.{u, v} f g).app P =
      (totalDerivedExtensionScalars.{u, u, v} g).functor.map
          ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app P) ≫
        (totalDerivedExtensionScalars.{u, u, v} g).comparison.app
          (((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P) ≫
        (extensionOfScalarsComplexComp.{u, v, wC} f g).inv.app P :=
  rfl

/-- The map from the composite of two derived extension-of-scalars functors to derived
extension of scalars along the composite, induced by the universal property. -/
private def compHom (f : A →+* B) (g : B →+* C) :
    (totalDerivedExtensionScalars.{u, u, v} f).functor ⋙
      (totalDerivedExtensionScalars.{u, u, v} g).functor ⟶
        (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor :=
  (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor.leftDerivedLift
    (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} A) (.up ℤ)) _
    (compComparison f g)

/-- The defining factorization of the induced map through the comparisons. -/
private lemma compHom_fac (f : A →+* B) (g : B →+* C)
    (P : CochainComplex (ModuleCat.{max u v} A) ℤ) :
    (compHom.{u, v} f g).app (DerivedCategory.Q.obj P) ≫
      (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app P =
    (compComparison.{u, v} f g).app P :=
  (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor.leftDerived_fac_app
    (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} A) (.up ℤ)) _
    (compComparison f g) P

/-- The induced map is an isomorphism, since all three comparisons are isomorphisms on a
K-flat complex and every object is the image of one. -/
private lemma isIso_compHom_app (f : A →+* B) (g : B →+* C)
    (X : DerivedCategory (ModuleCat.{max u v} A)) :
    IsIso ((compHom.{u, v} f g).app X) := by
  have hα (P : CochainComplex (ModuleCat.{max u v} A) ℤ) (hP : P.KFlat) :
      IsIso ((compHom.{u, v} f g).app (DerivedCategory.Q.obj P)) := by
    have hD := (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison_isIso_of_kFlat P hP
    have hfP := (totalDerivedExtensionScalars.{u, u, v} f).comparison_isIso_of_kFlat P hP
    have hgP := (totalDerivedExtensionScalars.{u, u, v} g).comparison_isIso_of_kFlat
      (((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)).obj P)
      (CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{u, u, v} f P hP)
    have t₁ : IsIso ((totalDerivedExtensionScalars.{u, u, v} g).functor.map
      ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app P)) := inferInstance
    have t₃ : IsIso ((extensionOfScalarsComplexComp.{u, v, wC} f g).inv.app P) := inferInstance
    have : IsIso ((compComparison.{u, v} f g).app P) := by
      rw [compComparison_app]
      exact IsIso.comp_isIso' t₁ (IsIso.comp_isIso' hgP t₃)
    rw [← compHom_fac] at this
    exact IsIso.of_isIso_comp_right _
      ((totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app P)
  obtain ⟨P, p, hP, -, hp, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, v}
    (DerivedCategory.Q.objPreimage X)
  exact (NatTrans.isIso_app_iff_of_iso (compHom.{u, v} f g)
    (asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso X)).mp (hα P hP)

/-- **The composition isomorphism for derived extension of scalars.** Deriving extension of
scalars along `f : A →+* B` and then along `g : B →+* C` is deriving extension of scalars along
`g.comp f`. -/
@[no_expose]
public def totalDerivedExtensionScalarsComp (f : A →+* B) (g : B →+* C) :
    (totalDerivedExtensionScalars.{u, u, v} f).functor ⋙
        (totalDerivedExtensionScalars.{u, u, v} g).functor ≅
      (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor :=
  @asIso _ _ _ _ (compHom.{u, v} f g)
    (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ (compHom.{u, v} f g)
      fun X ↦ isIso_compHom_app.{u, v} f g X)

end Comp

section Unit

variable [HasDerivedCategory.{wA} (ModuleCat.{max u v} A)]
  [HasDerivedCategory.{wB} (ModuleCat.{max u v} B)]

/-- **The unit isomorphism for derived extension of scalars.** Derived extension of scalars
along the identity homomorphism of `R` is the identity functor of `D(R)`. -/
@[no_expose]
public def totalDerivedExtensionScalarsId (R : Type u) [CommRing R]
    [HasDerivedCategory.{wA} (ModuleCat.{max u v} R)] :
    𝟭 (DerivedCategory (ModuleCat.{max u v} R)) ≅
      (totalDerivedExtensionScalars.{u, u, v} (RingHom.id R)).functor := by
  let D := totalDerivedExtensionScalars.{u, u, v} (RingHom.id R)
  let e : DerivedCategory.Q ⋙ 𝟭 (DerivedCategory (ModuleCat.{max u v} R)) ≅
      extensionOfScalarsComplexGeneral.{u, v, u} (RingHom.id R) :=
    (Functor.rightUnitor _) ≪≫ (extensionOfScalarsComplexId.{u, v, wA} R).symm
  have := Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (.up ℤ)) _ e
  change 𝟭 _ ≅ D.functor
  letI : D.functor.IsLeftDerivedFunctor D.comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (.up ℤ)) := D.isLeftDerived
  exact Functor.leftDerivedUnique D.functor (𝟭 _) e.hom D.comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (.up ℤ))

end Unit

end CochainComplex.DerivedExtensionScalars

end
