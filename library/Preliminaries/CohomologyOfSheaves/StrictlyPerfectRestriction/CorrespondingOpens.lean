/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictRestrict.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictRestrictComp.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictRestrictUnit.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictPseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules

/-!
# Modules on an open subspace of an open subspace

Let `U` be an open of a ringed space `X`, let `V` be an open of the ringed space `U` and let `W` be
the open of `X` which corresponds to it. Modules on the open subspace `V` of `U` are equivalent to
modules on the open subspace `W` of `X`, compatibly with restriction from `X` and with strictly
perfect complexes.

## Main definitions

* `AlgebraicGeometry.RingedSpace.CorrespondingOpens`: a pair `(W, V)` as above.
* `AlgebraicGeometry.RingedSpace.CorrespondingOpens.compareEquiv`: the equivalence of categories of
  modules, and `AlgebraicGeometry.RingedSpace.CorrespondingOpens.compare`, its functor.
* `AlgebraicGeometry.RingedSpace.CorrespondingOpens.tripleRestrictIso` and
  `AlgebraicGeometry.RingedSpace.CorrespondingOpens.restrictComplexCompareIso`: restriction to `U`
  and then to `V`, followed by the equivalence, is restriction to `W`.
* `AlgebraicGeometry.RingedSpace.CorrespondingOpens.unitIso`: the equivalence preserves the
  structure sheaf.

## Main results

* `AlgebraicGeometry.RingedSpace.CorrespondingOpens.isStrictlyPerfect_compare` and
  `AlgebraicGeometry.RingedSpace.CorrespondingOpens.isStrictlyPerfect_compareInverse`: the
  equivalence and its inverse preserve strictly perfect complexes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits StrictlyPerfect TopologicalSpace

universe u

namespace AlgebraicGeometry.RingedSpace

/-- An open of `X` contained in the open `U`, together with the corresponding open of the ringed
space `U`. -/
structure CorrespondingOpens (X : RingedSpace.{u, u}) (U : Opens X.carrier) where
  /-- The open of `X`. -/
  base : Opens X.carrier
  /-- The open of the ringed space `U`. -/
  sub : Opens (X.restrict U.isOpenEmbedding).carrier
  /-- The open of `X` is contained in `U`. -/
  le_base : base ≤ U
  /-- A point of `U` lies in the one open exactly if it lies in the other. -/
  mem_sub_iff (p : U) : p ∈ sub ↔ (p : X.carrier) ∈ base

namespace CorrespondingOpens

variable {X : RingedSpace.{u, u}} {U : Opens X.carrier}

/-- The pair given by an open `V` of the ringed space `U` and its image in `X`. -/
@[simps]
def ofSub (U : Opens X.carrier) (V : Opens (X.restrict U.isOpenEmbedding).carrier) :
    CorrespondingOpens X U where
  base := U.isOpenEmbedding.functor.obj V
  sub := V
  le_base := by rintro x ⟨p, -, rfl⟩; exact p.2
  mem_sub_iff p := ⟨fun hp ↦ ⟨p, hp, rfl⟩, by rintro ⟨q, hq, hqp⟩; exact Subtype.ext hqp ▸ hq⟩

/-- The pair given by an open `W ≤ U` of `X` and its preimage in `U`. -/
@[simps]
def ofBase {W : Opens X.carrier} (hWU : W ≤ U) : CorrespondingOpens X U where
  base := W
  sub := (Opens.map U.inclusion').obj W
  le_base := hWU
  mem_sub_iff _ := Iff.rfl

variable (D : CorrespondingOpens X U)

/-- The open subspace `V` of the ringed space `U`. It is an abbreviation, so that the instances for
its modules apply. -/
abbrev subspace : RingedSpace.{u, u} :=
  (X.restrict U.isOpenEmbedding).restrict D.sub.isOpenEmbedding

/-- The open subspace `W` of the ringed space `X`. It is an abbreviation, so that the instances for
its modules apply. -/
abbrev basespace : RingedSpace.{u, u} := X.restrict D.base.isOpenEmbedding

/-! ### The equivalence of categories of modules -/

/-- The map from `V` to `W` which is the identity on the points of `X`. -/
def homToBase : D.subspace.carrier ⟶ D.basespace.carrier :=
  TopCat.ofHom ⟨fun p ↦ ⟨(show ↥U from p.1).1, (D.mem_sub_iff (show ↥U from p.1)).1 p.2⟩,
    by apply Continuous.subtype_mk; exact continuous_subtype_val.comp continuous_subtype_val⟩

/-- The map from `W` to `V` which is the identity on the points of `X`. -/
def homToSub : D.basespace.carrier ⟶ D.subspace.carrier :=
  TopCat.ofHom ⟨fun q ↦ ⟨⟨(show ↥D.base from q).1, D.le_base q.2⟩,
      (D.mem_sub_iff ⟨(show ↥D.base from q).1, D.le_base q.2⟩).2 q.2⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

/-- The sites of opens of `W` and of `V` are equivalent. -/
def sitesEquiv : Opens D.basespace.carrier ≌ Opens D.subspace.carrier where
  functor := Opens.map D.homToBase
  inverse := Opens.map D.homToSub
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The functor from the opens of `W` to those of `V` is continuous. -/
instance isContinuous_sitesEquiv_functor :
    D.sitesEquiv.functor.IsContinuous (Opens.grothendieckTopology D.basespace.carrier)
      (Opens.grothendieckTopology D.subspace.carrier) :=
  inferInstanceAs ((Opens.map D.homToBase).IsContinuous _ _)

/-- The functor from the opens of `V` to those of `W` is continuous. -/
instance isContinuous_sitesEquiv_inverse :
    D.sitesEquiv.inverse.IsContinuous (Opens.grothendieckTopology D.subspace.carrier)
      (Opens.grothendieckTopology D.basespace.carrier) :=
  inferInstanceAs ((Opens.map D.homToSub).IsContinuous _ _)

/-- An open of `W` and its preimage in `V` have the same image in `X`. -/
def opensCompare :
    Opens.map D.homToBase ⋙ D.sub.isOpenEmbedding.functor ⋙ U.isOpenEmbedding.functor ≅
      D.base.isOpenEmbedding.functor :=
  NatIso.ofComponents (fun Z ↦ eqToIso (by
    ext x
    constructor
    · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨_, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨D.homToSub q, hq, rfl⟩, rfl⟩)) fun _ ↦ Subsingleton.elim _ _

/-- An open of `V` and its preimage in `W` have the same image in `X`. -/
def opensCompareInv :
    Opens.map D.homToSub ⋙ D.base.isOpenEmbedding.functor ≅
      D.sub.isOpenEmbedding.functor ⋙ U.isOpenEmbedding.functor :=
  (Functor.isoWhiskerLeft (Opens.map D.homToSub) D.opensCompare).symm

/-- The structure sheaf of `W` is that of `V`, read along the equivalence of sites. -/
def structureSheafCompare :
    structureSheafOfRings D.basespace ≅
      (D.sitesEquiv.functor.sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology D.basespace.carrier)
        (Opens.grothendieckTopology D.subspace.carrier)).obj
        (structureSheafOfRings D.subspace) :=
  ObjectProperty.isoMk _
    (Functor.isoWhiskerRight (NatIso.op D.opensCompare) (structureSheafOfRings X).obj)

/-- The structure sheaf of `V` is that of `W`, read along the equivalence of sites. -/
def structureSheafCompareInv :
    structureSheafOfRings D.subspace ≅
      (D.sitesEquiv.inverse.sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology D.subspace.carrier)
        (Opens.grothendieckTopology D.basespace.carrier)).obj
        (structureSheafOfRings D.basespace) :=
  ObjectProperty.isoMk _
    (Functor.isoWhiskerRight (NatIso.op D.opensCompareInv) (structureSheafOfRings X).obj)

/-- A presheaf on `X` takes any two composable morphisms with composite `h` to maps with composite
the image of `h`, whatever the morphism `h`. -/
private theorem map_eq_comp (O : (Opens X.carrier)ᵒᵖ ⥤ RingCat.{u}) {A B C : (Opens X.carrier)ᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C) : O.map h = O.map f ≫ O.map g := by
  rw [← O.map_comp]
  congr 1

/-- A presheaf on `X` takes three composable morphisms which return to their source to maps with
composite the identity. -/
private theorem map_comp_comp_eq_id (O : (Opens X.carrier)ᵒᵖ ⥤ RingCat.{u})
    {A B C : (Opens X.carrier)ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C) (k : C ⟶ A) :
    O.map f ≫ O.map g ≫ O.map k = 𝟙 _ := by
  rw [← O.map_comp, ← O.map_comp, ← O.map_id]
  congr 1

/-- Modules on the open subspace `V` of `U` are equivalent to modules on the open subspace `W` of
`X`. -/
def compareEquiv : OXMod.{u, u} D.subspace ≌ OXMod.{u, u} D.basespace :=
  SheafOfModules.pushforwardPushforwardEquivalence D.sitesEquiv D.structureSheafCompare.hom
    D.structureSheafCompareInv.hom
    (by ext Z : 2; exact map_eq_comp (structureSheafOfRings X).obj _ _ _)
    (by ext Z : 2; exact map_comp_comp_eq_id (structureSheafOfRings X).obj _ _ _)

/-- The functor from modules on the open subspace `V` of `U` to modules on the open subspace `W` of
`X`. -/
def compare : OXMod.{u, u} D.subspace ⥤ OXMod.{u, u} D.basespace :=
  D.compareEquiv.functor

/-- The comparison functor is an equivalence. -/
instance compare_isEquivalence : D.compare.IsEquivalence :=
  inferInstanceAs D.compareEquiv.functor.IsEquivalence

/-- The comparison functor is additive. -/
instance compare_additive : D.compare.Additive where
  map_add := by intros; ext; rfl

/-! ### Compatibility with restriction -/

/-- The functor taking an open of `V` to its image in `X`. -/
def subOpens : Opens D.subspace.carrier ⥤ Opens X.carrier :=
  restrictOpensInclusion (X.restrict U.isOpenEmbedding) D.sub ⋙ restrictOpensInclusion X U

/-- The functor taking an open of `V` to its image in `X` is continuous. -/
instance isContinuous_subOpens :
    D.subOpens.IsContinuous (Opens.grothendieckTopology D.subspace.carrier)
      (Opens.grothendieckTopology X.carrier) :=
  Functor.isContinuous_comp (restrictOpensInclusion (X.restrict U.isOpenEmbedding) D.sub)
    (restrictOpensInclusion X U) (Opens.grothendieckTopology D.subspace.carrier)
    (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
    (Opens.grothendieckTopology X.carrier)

/-- The structure sheaf of `V` is that of `X`, read along
`AlgebraicGeometry.RingedSpace.CorrespondingOpens.subOpens`. -/
def subStructureSheafHom :
    structureSheafOfRings D.subspace ⟶
      (D.subOpens.sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology D.subspace.carrier)
        (Opens.grothendieckTopology X.carrier)).obj (structureSheafOfRings X) :=
  𝟙 (structureSheafOfRings D.subspace)

/-- The functor taking an open of `W` to the image in `X` of its preimage in `V`. -/
def tripleOpens : Opens D.basespace.carrier ⥤ Opens X.carrier :=
  Opens.map D.homToBase ⋙ D.subOpens

/-- The functor taking an open of `W` to the image in `X` of its preimage in `V` is continuous. -/
instance isContinuous_tripleOpens :
    D.tripleOpens.IsContinuous (Opens.grothendieckTopology D.basespace.carrier)
      (Opens.grothendieckTopology X.carrier) :=
  Functor.isContinuous_of_iso (F₁ := restrictOpensInclusion X D.base) D.opensCompare.symm
    (Opens.grothendieckTopology D.basespace.carrier)
    (Opens.grothendieckTopology X.carrier)

/-- The structure sheaf of `W` is that of `X`, read along
`AlgebraicGeometry.RingedSpace.CorrespondingOpens.tripleOpens`. -/
def tripleStructureSheafHom :
    structureSheafOfRings D.basespace ⟶
      (D.tripleOpens.sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology D.basespace.carrier)
        (Opens.grothendieckTopology X.carrier)).obj (structureSheafOfRings X) :=
  D.structureSheafCompare.hom

/-- The image in `X` of an open of `W` is that of its preimage in `V`. -/
def tripleOpensIso : restrictOpensInclusion X D.base ≅ D.tripleOpens := D.opensCompare.symm

/-- Along `AlgebraicGeometry.RingedSpace.CorrespondingOpens.tripleOpensIso`, the comparison of the
structure sheaf of `W` with that of `X` is the identity. -/
theorem tripleStructureSheafHom_comp :
    D.tripleStructureSheafHom ≫
        (Functor.sheafPushforwardContinuousNatTrans D.tripleOpensIso.hom RingCat.{u}
          (Opens.grothendieckTopology D.basespace.carrier)
          (Opens.grothendieckTopology X.carrier)).app (structureSheafOfRings X) =
      𝟙 (structureSheafOfRings D.basespace) := by
  ext : 2
  funext Z
  exact (map_eq_comp (structureSheafOfRings X).obj _ _ (𝟙 _)).symm.trans
    (CategoryTheory.Functor.map_id _ _)

/-- Restriction from `X` to `U` and then to `V`, followed by the comparison functor, is restriction
to `W`. -/
def tripleRestrictIso :
    restrictModules X U ⋙ restrictModules (X.restrict U.isOpenEmbedding) D.sub ⋙ D.compare ≅
      restrictModules X D.base :=
  let e₁ : restrictModules X U ⋙ restrictModules (X.restrict U.isOpenEmbedding) D.sub ⋙
      D.compare ≅ SheafOfModules.pushforward.{u} D.tripleStructureSheafHom :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (Iso.refl _ : _ ≅ SheafOfModules.pushforward.{u} D.subStructureSheafHom) D.compare ≪≫
        Iso.refl _
  let e₂ : SheafOfModules.pushforward.{u} D.tripleStructureSheafHom ≅
      SheafOfModules.pushforward.{u} (F := restrictOpensInclusion X D.base)
        (𝟙 (structureSheafOfRings D.basespace)) :=
    SheafOfModules.pushforwardCongr₂ D.tripleStructureSheafHom D.tripleOpensIso
      D.tripleStructureSheafHom_comp
  let e₃ : SheafOfModules.pushforward.{u} (F := restrictOpensInclusion X D.base)
      (𝟙 (structureSheafOfRings D.basespace)) ≅ restrictModules X D.base := Iso.refl _
  e₁ ≪≫ e₂ ≪≫ e₃

/-- Restriction of a complex from `X` to `U` and then to `V`, followed by the comparison functor, is
its restriction to `W`. -/
def restrictComplexCompareIso (K : CochainComplex (OXMod.{u, u} X) ℤ) :
    (D.compare.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (restrictComplex (restrictComplex K U) D.sub) ≅ restrictComplex K D.base :=
  (Functor.mapHomologicalComplexCompIso
      (Iso.refl (restrictModules (X.restrict U.isOpenEmbedding) D.sub ⋙ D.compare))
      (ComplexShape.up ℤ)).app (restrictComplex K U) ≪≫
    (Functor.mapHomologicalComplexCompIso D.tripleRestrictIso (ComplexShape.up ℤ)).app K

/-! ### Strictly perfect complexes -/

/-- The comparison functor takes the structure sheaf of `V` to that of `W`. -/
def unitIso : D.compare.obj (structureModule D.subspace) ≅ structureModule D.basespace :=
  SheafOfModules.pushforwardUnitIso D.structureSheafCompare.hom

/-- The comparison functor preserves strictly perfect complexes. -/
theorem isStrictlyPerfect_compare {P : CochainComplex (OXMod.{u, u} D.subspace) ℤ}
    (hP : IsStrictlyPerfect P) :
    IsStrictlyPerfect ((D.compare.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
  isStrictlyPerfect_map D.compare D.unitIso hP

/-! ### The inverse of the comparison functor -/

/-- The functor from modules on the open subspace `W` of `X` to modules on the open subspace `V` of
`U`, inverse to the comparison functor. -/
def compareInverse : OXMod.{u, u} D.basespace ⥤ OXMod.{u, u} D.subspace := D.compareEquiv.inverse

/-- The inverse of the comparison functor is an equivalence. -/
instance compareInverse_isEquivalence : D.compareInverse.IsEquivalence :=
  inferInstanceAs D.compareEquiv.inverse.IsEquivalence

/-- The inverse of the comparison functor is additive. -/
instance compareInverse_additive : D.compareInverse.Additive :=
  have : D.compareEquiv.functor.Additive := D.compare_additive
  inferInstanceAs D.compareEquiv.inverse.Additive

/-- The inverse of the comparison functor preserves strictly perfect complexes. -/
theorem isStrictlyPerfect_compareInverse {P : CochainComplex (OXMod.{u, u} D.basespace) ℤ}
    (hP : IsStrictlyPerfect P) :
    IsStrictlyPerfect ((D.compareInverse.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
  isStrictlyPerfect_map D.compareInverse (D.compareInverse.mapIso D.unitIso.symm ≪≫
    (D.compareEquiv.unitIso.app (structureModule D.subspace)).symm) hP

/-- Restriction from `X` to `W`, followed by the inverse of the comparison functor, is restriction
to `U` and then to `V`. -/
def restrictCompareInverseIso :
    restrictModules X D.base ⋙ D.compareInverse ≅
      restrictModules X U ⋙ restrictModules (X.restrict U.isOpenEmbedding) D.sub :=
  Functor.isoWhiskerRight D.tripleRestrictIso.symm D.compareInverse ≪≫
    Functor.isoWhiskerLeft (restrictModules X U ⋙
      restrictModules (X.restrict U.isOpenEmbedding) D.sub) D.compareEquiv.unitIso.symm ≪≫
    Functor.rightUnitor _

/-- Restriction of a complex from `X` to `W`, followed by the inverse of the comparison functor, is
its restriction to `U` and then to `V`. -/
def restrictComplexCompareInverseIso (K : CochainComplex (OXMod.{u, u} X) ℤ) :
    (D.compareInverse.mapHomologicalComplex (ComplexShape.up ℤ)).obj (restrictComplex K D.base) ≅
      restrictComplex (restrictComplex K U) D.sub :=
  (Functor.mapHomologicalComplexCompIso D.restrictCompareInverseIso (ComplexShape.up ℤ)).app K ≪≫
    ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (restrictModules X U ⋙ restrictModules (X.restrict U.isOpenEmbedding) D.sub))
      (ComplexShape.up ℤ)).app K).symm

end CorrespondingOpens

end AlgebraicGeometry.RingedSpace

end
