/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ElementaryDistinguishedSquareLiftCounts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietoris
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAbelianExtensionByZeroCounit

/-!
# Lifts of a geometric point along the morphisms of an elementary distinguished square

Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square of algebraic spaces and `P = U ×_W
V`.  A geometric point of `W` in `U` has exactly one lift to `U`.  A geometric point outside `U` has
no lift to `U` and `P`, and exactly one to `V`. So the stalks at geometric points of the
extensions by zero in the Mayer–Vietoris sequence (Stacks 08GV) are zero or isomorphic to the
stalk of the sheaf.

## Main definitions

* `AlgebraicGeometry.Space.uniqueGeometricPointLiftEdsOpenHom`: the lift to `U` of a point in `U`.
* `AlgebraicGeometry.Space.uniqueGeometricPointLiftEdsEtaleHom`: the lift to `V` of a point
  outside `U`.

## Main results

* `AlgebraicGeometry.Space.isEmpty_geometricPointLift_edsOpenHom_of_notMem`,
  `AlgebraicGeometry.Space.isEmpty_geometricPointLift_edsInterHom_of_notMem`: points outside `U`.
* `AlgebraicGeometry.Space.isZero_sheafFiber_edsOpen_shriek_of_notMem`,
  `AlgebraicGeometry.Space.isZero_sheafFiber_edsInter_shriek_of_notMem`,
  `AlgebraicGeometry.Space.isIso_sheafFiber_edsEtale_counit_of_notMem`,
  `AlgebraicGeometry.Space.isIso_sheafFiber_edsOpen_counit_of_mem`: the stalks of the extensions
  by zero.

## References

* [Stacks Project, Tag 08GV](https://stacks.math.columbia.edu/tag/08GV)
* [Stacks Project, Tag 08GU](https://stacks.math.columbia.edu/tag/08GU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
  (x : GeometricPoint B S hS W.1)

/-- The lift to `U` that is given by a lift to `U ×_W V`. -/
def edsInterLiftToOpen
    (t : GeometricPointLift B S hS (edsInterHom B S hS hsq).hom x) :
    GeometricPointLift B S hS (edsOpenHom B S hS hsq).hom x :=
  ⟨(edsFst B S hS hsq).hom.app (op (x.val.siteObject B S hS W.1)) t.1, t.2⟩

/-- A geometric point of `W` in `U` has exactly one lift to `U`. -/
@[instance_reducible]
def uniqueGeometricPointLiftEdsOpenHom
    (hx : x.image ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    Unique (GeometricPointLift B S hS (edsOpenHom B S hS hsq).hom x) := by
  have hne := (nonempty_geometricPointLift_ι_iff_mem_range_pointsMap B S hS W.2 Uo
    hsq.isOpenSubspace x).2 hx
  haveI hss : Subsingleton (GeometricPointLift B S hS (edsOpenHom B S hS hsq).hom x) :=
    subsingleton_geometricPointLift_of_mono B S hS Uo.ι inferInstance x
  exact uniqueOfSubsingleton hne.some

/-- A geometric point of `W` outside `U` has no lift to `U`. -/
theorem isEmpty_geometricPointLift_edsOpenHom_of_notMem
    (hx : x.image ∉ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsEmpty (GeometricPointLift B S hS (edsOpenHom B S hS hsq).hom x) :=
  not_nonempty_iff.1 fun h ↦ hx ((nonempty_geometricPointLift_ι_iff_mem_range_pointsMap
    B S hS W.2 Uo hsq.isOpenSubspace x).1 h)

/-- A geometric point of `W` outside `U` has no lift to `U ×_W V`. -/
theorem isEmpty_geometricPointLift_edsInterHom_of_notMem
    (hx : x.image ∉ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsEmpty (GeometricPointLift B S hS (edsInterHom B S hS hsq).hom x) :=
  have h := isEmpty_geometricPointLift_edsOpenHom_of_notMem B S hS hsq x hx
  ⟨fun t ↦ h.elim (edsInterLiftToOpen B S hS hsq x t)⟩

/-- A geometric point of `W` outside `U` has exactly one lift to `V`. -/
@[instance_reducible]
def uniqueGeometricPointLiftEdsEtaleHom
    (hx : x.image ∉ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    Unique (GeometricPointLift B S hS (edsEtaleHom B S hS hsq).hom x) := by
  have hne := nonempty_geometricPointLift_of_notMem_range_pointsMap B S hS W.2 Uo fV hsq x hx
  haveI hss : Subsingleton (GeometricPointLift B S hS (edsEtaleHom B S hS hsq).hom x) :=
    subsingleton_geometricPointLift_of_notMem_range_pointsMap B S hS W.2 Uo fV hsq x hx
  exact uniqueOfSubsingleton hne.some

/-! ### Stalks of the extensions by zero -/

section Stalks

variable (G : Sheaf (SmallEtale.topology B S hS W.1) AddCommGrpCat.{u})

/-- The stalk at a geometric point outside `U` of the extension by zero of `G|_U` is zero. -/
theorem isZero_sheafFiber_edsOpen_shriek_of_notMem
    (hx : x.image ∉ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsZero ((etaleSitePoint B S hS W.1 x W.2).sheafFiber.obj
      ((abelianEtaleExtensionByZero B S hS (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq)).obj
        ((abelianEtaleRestriction B S hS (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq)).obj G))) :=
  have := isEmpty_geometricPointLift_edsOpenHom_of_notMem B S hS hsq x hx
  EtaleShriekStalk.isZero_stalkExtensionByZero_of_isEmpty B S hS
    (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq) x _

/-- The stalk at a geometric point outside `U` of the extension by zero of `G|_P`, for `P = U ×_W
V`, is zero. -/
theorem isZero_sheafFiber_edsInter_shriek_of_notMem
    (hx : x.image ∉ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsZero ((etaleSitePoint B S hS W.1 x W.2).sheafFiber.obj
      ((abelianEtaleExtensionByZero B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq)).obj
        ((abelianEtaleRestriction B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq)).obj G))) :=
  have := isEmpty_geometricPointLift_edsInterHom_of_notMem B S hS hsq x hx
  EtaleShriekStalk.isZero_stalkExtensionByZero_of_isEmpty B S hS
    (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq) x _

/-- The morphism from the extension by zero of `G|_V` to `G` is an isomorphism on the stalks at
the geometric points outside `U`. -/
theorem isIso_sheafFiber_edsEtale_counit_of_notMem
    (hx : x.image ∉ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsIso ((etaleSitePoint B S hS W.1 x W.2).sheafFiber.map
      ((abelianEtaleExtensionByZeroAdjunction B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).counit.app G)) :=
  have := uniqueGeometricPointLiftEdsEtaleHom B S hS hsq x hx
  EtaleShriekStalk.isIso_sheafFiber_counit_of_unique B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq) x G

/-- The morphism from the extension by zero of `G|_U` to `G` is an isomorphism on the stalks at
the geometric points of `U`. -/
theorem isIso_sheafFiber_edsOpen_counit_of_mem
    (hx : x.image ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsIso ((etaleSitePoint B S hS W.1 x W.2).sheafFiber.map
      ((abelianEtaleExtensionByZeroAdjunction B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq)).counit.app G)) :=
  have := uniqueGeometricPointLiftEdsOpenHom B S hS hsq x hx
  EtaleShriekStalk.isIso_sheafFiber_counit_of_unique B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq) x _

end Stalks

end AlgebraicGeometry.Space

end
