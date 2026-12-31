/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FlatteningNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.MoreOnAlgebra.TorsionFree
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.MoreOnFlatness.Flattening.FibreSupportDimension
public import SchemeTheory.MoreOnFlatness.Flattening.StrictTransformFlatnessShortExact

/-!
# Flattening neighbourhoods

## Main definitions

* `AlgebraicGeometry.FlatteningNeighborhood`: étale neighbourhoods of a point of `X` and of its
  image in `S`, with a centre on the second whose blowup makes the strict transform of `F` flat.

## Main results

* `AlgebraicGeometry.nonempty_flatteningNeighborhood_of_notMem_supp`: points outside the support of
  `F` have a flattening neighbourhood.
* `AlgebraicGeometry.nonempty_flatteningNeighborhood_of_elementaryDevissage`: an elementary
  dévissage gives a flattening neighbourhood if the strict transform of its module on the smooth
  scheme can be made flat.

## References

* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
* [Stacks Project, Tag 0814](https://stacks.math.columbia.edu/tag/0814)
* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- An étale neighbourhood of `x` in `X`, a quasi-compact étale scheme over `S`, a compatible
morphism between them, and an ideal of finite presentation on the second with support outside the
inverse image of `U` whose blowup makes the strict transform of `F` flat. -/
structure FlatteningNeighborhood {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    [F.IsQuasicoherent] (U : S.Opens) (x : X) where
  /-- The étale neighbourhood of the base. -/
  base : Scheme.{u}
  /-- The étale neighbourhood of the source. -/
  source : Scheme.{u}
  /-- The morphism to `S`. -/
  toBase : base ⟶ S
  /-- The morphism to `X`. -/
  toSource : source ⟶ X
  /-- The morphism over `f`. -/
  map : source ⟶ base
  /-- The point over `x`. -/
  point : source
  /-- The point maps to `x`. -/
  point_eq : toSource point = x
  /-- The neighbourhood of the base is étale over `S`. -/
  etale_base : Etale toBase
  /-- The neighbourhood of the base is quasi-compact over `S`. -/
  quasiCompact_base : QuasiCompact toBase
  /-- The neighbourhood of the source is étale over `X`. -/
  etale_source : Etale toSource
  /-- The morphism `map` lies over `f`. -/
  commutes : toSource ≫ f = map ≫ toBase
  /-- The centre of the blowup. -/
  center : base.IdealSheafData
  /-- The centre is of finite presentation with support outside the inverse image of `U`. -/
  admissible : FinitePresentation center.subschemeι ∧
    Disjoint (toBase ⁻¹ᵁ U : Set base) (center.support : Set base)
  /-- The strict transform of the inverse image of `F` is flat over the blowup. -/
  flat :
    IsFlatOver (pullback.snd map (blowUpToBase center)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf map (blowUpToBase center) (exceptionalIdeal center)
        ((Scheme.Modules.pullback toSource).obj F))

/-! ### Away from the support -/

/-- A point outside the support of `F` has a flattening neighbourhood. -/
theorem nonempty_flatteningNeighborhood_of_notMem_supp {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (U : S.Opens) (x : X)
    (hx : x ∉ SheafOfModules.supp F) :
    Nonempty (FlatteningNeighborhood f F U x) := by
  let W : X.Opens :=
    ⟨(SheafOfModules.supp F)ᶜ, (SheafOfModules.isClosed_supp F).isOpen_compl⟩
  let G := (Scheme.Modules.pullback W.ι).obj F
  have hG : IsFlatOver (W.ι ≫ f).toLRSHom.toShHom G := fun y ↦
    isFlatOverAt_of_notMem_supp _ _ _ (by rw [DCAG.Modules.supp_pullback]; exact y.2)
  exact ⟨{
    base := S
    source := W.toScheme
    toBase := 𝟙 S
    toSource := W.ι
    map := W.ι ≫ f
    point := ⟨x, hx⟩
    point_eq := rfl
    etale_base := inferInstance
    quasiCompact_base := inferInstance
    etale_source := inferInstance
    commutes := by simp
    center := ⊤
    admissible := ⟨⟨inferInstance, inferInstance, inferInstance⟩, by simp⟩
    flat := isFlatOver_strictTransformSheaf_of_isFlatOver (W.ι ≫ f) ⊤ G hG }⟩

/-! ### From a dévissage -/

/-- Let `i : Z ⟶ X` and `π : Z ⟶ Y` be affine morphisms over `S`.  If the strict transform of
`π_* G` is flat over the blowup of `S`, then so is that of a module isomorphic to `i_* G`. -/
private theorem isFlatOver_strictTransformSheaf_of_pushforward_iso {Z X Y S : Scheme.{u}}
    (i : Z ⟶ X) (π : Z ⟶ Y) (h : X ⟶ S) (g : Y ⟶ S) [IsAffineHom i] [IsAffineHom π]
    (hcomm : i ≫ h = π ≫ g) (I : S.IdealSheafData) (G : Z.Modules) [G.IsQuasicoherent]
    {F : X.Modules} (e : (Scheme.Modules.pushforward i).obj G ≅ F)
    (hM : IsFlatOver (pullback.snd g (blowUpToBase I)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf g (blowUpToBase I) (exceptionalIdeal I)
        ((Scheme.Modules.pushforward π).obj G))) :
    IsFlatOver (pullback.snd h (blowUpToBase I)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf h (blowUpToBase I) (exceptionalIdeal I) F) := by
  refine isFlatOver_strictTransformSheaf_of_iso h I e
    ((isFlatOver_strictTransformSheaf_iff_pushforward i h I G).mp ?_)
  rw [hcomm]
  exact (isFlatOver_strictTransformSheaf_iff_pushforward π g I G).mpr hM

/-- Let `D` be an elementary dévissage of `F` at `x`.  If some blowup makes the strict transform of
the direct image of its module to the smooth scheme flat, then `x` has a flattening neighbourhood.
-/
theorem nonempty_flatteningNeighborhood_of_elementaryDevissage {X S : Scheme.{u}}
    [QuasiSeparatedSpace S] (f : X ⟶ S) (F : X.Modules) [F.IsQuasicoherent] (U : S.Opens)
    (x : X)
    (hx : f.asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
    (D : ElementaryDevissage f F x hx)
    (hflat : ∃ I : D.V.scheme.IdealSheafData,
      (FinitePresentation I.subschemeι ∧
        Disjoint (D.V.toBase ⁻¹ᵁ U : Set D.V.scheme) (I.support : Set D.V.scheme)) ∧
      IsFlatOver (pullback.snd D.h (blowUpToBase I)).toLRSHom.toShHom
        (DCAG.StrictTransform.sheaf D.h (blowUpToBase I) (exceptionalIdeal I)
          ((Scheme.Modules.pushforward D.π).obj D.G))) :
    Nonempty (FlatteningNeighborhood f F U x) := by
  have := D.quasicoherent_G
  have := D.finite_π
  have := D.closedImmersion
  have := D.affine_V
  obtain ⟨I, hI, hM⟩ := hflat
  exact ⟨{
    base := D.V.scheme
    source := D.U.scheme
    toBase := D.V.toBase
    toSource := D.U.toBase
    map := D.toBase
    point := D.U.point
    point_eq := D.U.map_point
    etale_base := inferInstance
    quasiCompact_base := inferInstance
    etale_source := inferInstance
    commutes := D.commutes_base
    center := I
    admissible := hI
    flat := isFlatOver_strictTransformSheaf_of_pushforward_iso D.i D.π D.toBase D.h
      D.commutes_closed I D.G D.sheafIso hM }⟩

end AlgebraicGeometry
