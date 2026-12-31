/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsSmallerBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings

/-!
# The points of an algebraic space and change of the base scheme

Let `h : W ⟶ S` be a morphism in a big fppf site. A presheaf `F` on the big fppf site of `W` gives a
presheaf `Λ_h F` on that of `S`, whose sections over `T ⟶ S` are the pairs of a factorization
`T ⟶ W` and a section of `F`. The points of `F` and of `Λ_h F` are the same, with the same topology.

## Main definitions

* `AlgebraicGeometry.Space.FieldValuedPoint.relocalize`,
  `AlgebraicGeometry.Space.FieldValuedPoint.derelocalize`: the points of `F` and `Λ_h F` with values
  in a field correspond.
* `AlgebraicGeometry.Space.pointsRelocalize`: the map from the points of `F` to those of `Λ_h F`.

## Main results

* `AlgebraicGeometry.Space.pointsRelocalize_bijective`: this map is bijective.
* `AlgebraicGeometry.Space.isOpen_pointsRelocalize_iff`,
  `AlgebraicGeometry.Space.isClosedMap_pointsRelocalize`,
  `AlgebraicGeometry.Space.continuous_pointsRelocalize`: it is a homeomorphism.
* `AlgebraicGeometry.Space.pointsRelocalize_naturality`: it is natural in `F`.

## References

* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (W S : Scheme.{u}) (hW : B.Contains W) (hS : B.Contains S)
  (h : B.obj hW ⟶ B.obj hS)

namespace Space

variable (F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u)

/-- A point of `F` over `W` with values in a field, as a point of `Λ_h F` over `S`. -/
def FieldValuedPoint.relocalize (p : FieldValuedPoint B W hW F) :
    FieldValuedPoint B S hS ((OverShriek.relocalizePresheafFunctor h).obj F) where
  carrier := p.carrier
  field := p.field
  contained := p.contained
  toBase := p.toBase ≫ h.hom
  value := OverShriek.relocalizeMk h F
    (⟨p.toBase⟩ : B.obj p.contained ⟶ B.obj hW) p.value rfl

/-- A point of `Λ_h F` over `S` with values in a field, as a point of `F` over `W`. -/
def FieldValuedPoint.derelocalize
    (q : FieldValuedPoint B S hS ((OverShriek.relocalizePresheafFunctor h).obj F)) :
    FieldValuedPoint B W hW F where
  carrier := q.carrier
  field := q.field
  contained := q.contained
  toBase := (q.value.1.1).hom
  value := q.value.1.2

/-- The restriction of the section of `relocalize p` along a morphism `f` over `S` is the
restriction of the section of `p` along a morphism over `W` with the same underlying morphism. -/
private theorem relocalize_map_value_val (p : FieldValuedPoint B W hW F)
    {r : FieldValuedPoint B S hS ((OverShriek.relocalizePresheafFunctor h).obj F)}
    (f : r.siteObject ⟶ (FieldValuedPoint.relocalize B W S hW hS h F p).siteObject)
    {ψ : B.obj r.contained ⟶ B.obj hW}
    (g : (Over.mk ψ : BigFppfOver B W hW) ⟶ Over.mk (⟨p.toBase⟩ : B.obj p.contained ⟶ B.obj hW))
    (hg : f.left = g.left) :
    (((OverShriek.relocalizePresheafFunctor h).obj F).map f.op
        (FieldValuedPoint.relocalize B W S hW hS h F p).value).1 = ⟨ψ, F.map g.op p.value⟩ :=
  OverShriek.sigmaMk_eq F p.value _ g hg

/-- An extension of the field of a point of `F` gives one of the corresponding point of `Λ_h F`. -/
theorem FieldValuedPoint.dominates_relocalize {r p : FieldValuedPoint B W hW F}
    (hd : FieldValuedPoint.Dominates B W hW F r p) :
    FieldValuedPoint.Dominates B S hS ((OverShriek.relocalizePresheafFunctor h).obj F)
      (FieldValuedPoint.relocalize B W S hW hS h F r)
      (FieldValuedPoint.relocalize B W S hW hS h F p) := by
  obtain ⟨f, hf⟩ := hd
  have hw : f.left.hom ≫ p.toBase = r.toBase := congrArg (fun k ↦ k.hom) (Over.w f)
  refine ⟨Over.homMk f.left (by
    ext
    have hbase : f.left.hom ≫ p.toBase ≫ h.hom = r.toBase ≫ h.hom := by
      rw [← hw, Category.assoc]
    exact hbase), Subtype.ext ((relocalize_map_value_val B W S hW hS h F p
      (r := FieldValuedPoint.relocalize B W S hW hS h F r) _ f rfl).trans ?_)⟩
  exact Sigma.ext rfl (heq_of_eq hf)

/-- An extension of the field of the point of `Λ_h F` that corresponds to `p` gives one of `p`. -/
theorem FieldValuedPoint.dominates_derelocalize
    {q : FieldValuedPoint B S hS ((OverShriek.relocalizePresheafFunctor h).obj F)}
    {p : FieldValuedPoint B W hW F}
    (hd : FieldValuedPoint.Dominates B S hS
      ((OverShriek.relocalizePresheafFunctor h).obj F) q
      (FieldValuedPoint.relocalize B W S hW hS h F p)) :
    FieldValuedPoint.Dominates B W hW F
      (FieldValuedPoint.derelocalize B W S hW hS h F q) p := by
  obtain ⟨f', hf'⟩ := hd
  have hfst : f'.left ≫ (⟨p.toBase⟩ : B.obj p.contained ⟶ B.obj hW) = q.value.1.1 :=
    congrArg Sigma.fst
      ((relocalize_map_value_val B W S hW hS h F p f' (Over.homMk f'.left rfl) rfl).symm.trans
        (congrArg Subtype.val hf'))
  refine ⟨Over.homMk f'.left hfst, ?_⟩
  exact eq_of_heq (Sigma.mk.inj
    ((relocalize_map_value_val B W S hW hS h F p f' (Over.homMk f'.left hfst) rfl).symm.trans
      (congrArg Subtype.val hf'))).2

/-- A point and its extension to a larger field have the same class. -/
private theorem class_eq_class_of_dominates {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p q : FieldValuedPoint B S hS G} (hd : FieldValuedPoint.Dominates B S hS G p q) :
    p.class B S hS G = q.class B S hS G :=
  FieldValuedPoint.class_eq_class_of_hasCommonExtension B S hS G
    ⟨p, FieldValuedPoint.dominates_refl B S hS G p, hd⟩

/-- A point of `Λ_h F` and the one obtained through `F` differ by an extension of the field. -/
theorem FieldValuedPoint.dominates_relocalize_derelocalize
    (q : FieldValuedPoint B S hS ((OverShriek.relocalizePresheafFunctor h).obj F)) :
    FieldValuedPoint.Dominates B S hS ((OverShriek.relocalizePresheafFunctor h).obj F)
      (FieldValuedPoint.relocalize B W S hW hS h F
        (FieldValuedPoint.derelocalize B W S hW hS h F q)) q := by
  have hb : (q.value.1.1).hom ≫ h.hom = q.toBase := congrArg (fun k ↦ k.hom) q.value.2
  refine ⟨Over.homMk (𝟙 (B.obj q.contained)) (by
    ext
    have hbase : 𝟙 _ ≫ q.toBase = (q.value.1.1).hom ≫ h.hom := by
      rw [hb, Category.id_comp]
    exact hbase), Subtype.ext (OverShriek.sigmaMk_eq_self F q.value.1.2 _ rfl)⟩

/-- The map from the points of `F` over `W` to the points of `Λ_h F` over `S`. -/
def pointsRelocalize :
    points B W hW F → points B S hS ((OverShriek.relocalizePresheafFunctor h).obj F) :=
  Quot.map (FieldValuedPoint.relocalize B W S hW hS h F)
    (fun _ _ hpq ↦ by
      obtain ⟨r, h₁, h₂⟩ := hpq
      exact ⟨FieldValuedPoint.relocalize B W S hW hS h F r,
        FieldValuedPoint.dominates_relocalize B W S hW hS h F h₁,
        FieldValuedPoint.dominates_relocalize B W S hW hS h F h₂⟩)

/-- The map `pointsRelocalize` maps the class of `p` to the class of `relocalize p`. -/
@[simp]
theorem pointsRelocalize_class (p : FieldValuedPoint B W hW F) :
    pointsRelocalize B W S hW hS h F (p.class B W hW F) =
      (FieldValuedPoint.relocalize B W S hW hS h F p).class B S hS _ := rfl

/-- The map `pointsRelocalize` is injective. -/
theorem pointsRelocalize_injective : Function.Injective (pointsRelocalize B W S hW hS h F) := by
  intro x y hxy
  induction x using Quot.ind with | _ p =>
  induction y using Quot.ind with | _ p' =>
  obtain ⟨r, h₁, h₂⟩ := (FieldValuedPoint.class_eq_class_iff B S hS _ _ _).1 hxy
  exact FieldValuedPoint.class_eq_class_of_hasCommonExtension B W hW F
    ⟨FieldValuedPoint.derelocalize B W S hW hS h F r,
      FieldValuedPoint.dominates_derelocalize B W S hW hS h F h₁,
      FieldValuedPoint.dominates_derelocalize B W S hW hS h F h₂⟩

/-- The map `pointsRelocalize` is surjective. -/
theorem pointsRelocalize_surjective : Function.Surjective (pointsRelocalize B W S hW hS h F) := by
  intro y
  induction y using Quot.ind with | _ q =>
  exact ⟨(FieldValuedPoint.derelocalize B W S hW hS h F q).class B W hW F,
    class_eq_class_of_dominates B S hS
      (FieldValuedPoint.dominates_relocalize_derelocalize B W S hW hS h F q)⟩

/-- The map `pointsRelocalize` is bijective. -/
theorem pointsRelocalize_bijective : Function.Bijective (pointsRelocalize B W S hW hS h F) :=
  ⟨pointsRelocalize_injective B W S hW hS h F, pointsRelocalize_surjective B W S hW hS h F⟩

/-- The map `pointsRelocalize` is natural in the presheaf. -/
theorem pointsRelocalize_naturality {F G : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u} (k : F ⟶ G)
    (x : points B W hW F) :
    pointsRelocalize B W S hW hS h G (pointsMap B W hW F k x) =
      pointsMap B S hS _ ((OverShriek.relocalizePresheafFunctor h).map k)
        (pointsRelocalize B W S hW hS h F x) := by
  induction x using Quot.ind with | _ p =>
  rfl

section Representable

variable (U : BigFppfOver B W hW)

/-- A point of the presheaf that `U` represents over `W`, as a point of the presheaf that it
represents over `S`. -/
def FieldValuedPoint.relocalizeRep
    (p : FieldValuedPoint B W hW (yoneda.obj U)) :
    FieldValuedPoint B S hS (yoneda.obj ((Over.map h).obj U)) where
  carrier := p.carrier
  field := p.field
  contained := p.contained
  toBase := p.toBase ≫ h.hom
  value := Over.homMk p.value.left (by
    have hbase : p.value.left ≫ (U.hom ≫ h) =
        (⟨p.toBase ≫ h.hom⟩ : B.obj p.contained ⟶ B.obj hS) :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) (Over.w p.value))
    exact hbase)

/-- A point of the presheaf that `U` represents over `S`, as a point of the presheaf that it
represents over `W`. -/
def FieldValuedPoint.derelocalizeRep
    (q : FieldValuedPoint B S hS (yoneda.obj ((Over.map h).obj U))) :
    FieldValuedPoint B W hW (yoneda.obj U) where
  carrier := q.carrier
  field := q.field
  contained := q.contained
  toBase := (q.value.left ≫ U.hom).hom
  value := Over.homMk q.value.left rfl

/-- The points `p` and `relocalizeRep p` give the same point of the scheme of `U`. -/
theorem schemePoint_relocalizeRep (p : FieldValuedPoint B W hW (yoneda.obj U)) :
    schemePoint B S hS ((Over.map h).obj U)
        (FieldValuedPoint.relocalizeRep B W S hW hS h U p) = schemePoint B W hW U p :=
  rfl

/-- The points `q` and `derelocalizeRep q` give the same point of the scheme of `U`. -/
theorem schemePoint_derelocalizeRep
    (q : FieldValuedPoint B S hS (yoneda.obj ((Over.map h).obj U))) :
    schemePoint B W hW U (FieldValuedPoint.derelocalizeRep B W S hW hS h U q) =
      schemePoint B S hS ((Over.map h).obj U) q :=
  rfl

variable {F} (a : yoneda.obj U ⟶ F)

/-- For a morphism `U ⟶ F`, the images of a point of `U` in the points of `Λ_h F` through `F` and
through the extended morphism agree. -/
theorem class_map_relocalizeChart_relocalizeRep
    (p : FieldValuedPoint B W hW (yoneda.obj U)) :
    (FieldValuedPoint.map B S hS _ (relocalizeChart B W S hW hS h a)
        (FieldValuedPoint.relocalizeRep B W S hW hS h U p)).class B S hS _ =
      (FieldValuedPoint.relocalize B W S hW hS h F
        (FieldValuedPoint.map B W hW _ a p)).class B S hS _ := by
  set e : (Over.mk (p.value.left ≫ U.hom) : BigFppfOver B W hW) ⟶
      Over.mk (⟨p.toBase⟩ : B.obj p.contained ⟶ B.obj hW) :=
    Over.homMk (𝟙 _) (by rw [Category.id_comp]; exact (Over.w p.value).symm) with hedef
  have heval : a.app (op (Over.mk (p.value.left ≫ U.hom))) (Over.homMk p.value.left rfl) =
      F.map e.op (a.app (op (Over.mk (⟨p.toBase⟩ : B.obj p.contained ⟶ B.obj hW))) p.value) := by
    have hcomp : (Over.homMk p.value.left rfl :
        (Over.mk (p.value.left ≫ U.hom) : BigFppfOver B W hW) ⟶ U) = e ≫ p.value := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, hedef]
      have hleft : p.value.left = 𝟙 _ ≫ p.value.left := (Category.id_comp _).symm
      exact hleft
    rw [hcomp]
    exact NatTrans.naturality_apply a e.op p.value
  have hgoal : (⟨(⟨p.toBase⟩ : B.obj p.contained ⟶ B.obj hW),
        a.app (op (Over.mk (⟨p.toBase⟩ : B.obj p.contained ⟶ B.obj hW))) p.value⟩ :
        Σ χ : B.obj p.contained ⟶ B.obj hW, F.obj (op (Over.mk χ)))
      = ⟨p.value.left ≫ U.hom,
          a.app (op (Over.mk (p.value.left ≫ U.hom))) (Over.homMk p.value.left rfl)⟩ := by
    rw [heval]
    exact (OverShriek.sigmaMk_eq_self F _ e rfl).symm
  exact class_eq_class_of_dominates B S hS
    ⟨𝟙 _, Subtype.ext ((OverShriek.sigmaMk_eq_self F _ _ rfl).trans hgoal)⟩

/-- The statement of `class_map_relocalizeChart_relocalizeRep` for a point over `S`. -/
theorem class_relocalize_map_derelocalizeRep
    (q : FieldValuedPoint B S hS (yoneda.obj ((Over.map h).obj U))) :
    (FieldValuedPoint.relocalize B W S hW hS h F
        (FieldValuedPoint.map B W hW _ a
          (FieldValuedPoint.derelocalizeRep B W S hW hS h U q))).class B S hS _ =
      (FieldValuedPoint.map B S hS _ (relocalizeChart B W S hW hS h a) q).class B S hS _ := by
  have hw : q.value.left ≫ (U.hom ≫ h) = (⟨q.toBase⟩ : B.obj q.contained ⟶ B.obj hS) :=
    Over.w q.value
  have hw' : q.value.left.hom ≫ U.hom.hom ≫ h.hom = q.toBase := congrArg (fun k ↦ k.hom) hw
  exact class_eq_class_of_dominates B S hS
    ⟨Over.homMk (𝟙 _) (by
        ext
        have hbase : 𝟙 _ ≫ q.toBase = (q.value.left ≫ U.hom).hom ≫ h.hom :=
          (Category.id_comp _).trans (hw'.symm.trans (Category.assoc _ _ _).symm)
        exact hbase),
      Subtype.ext (OverShriek.sigmaMk_eq_self F _ _ rfl)⟩

end Representable

/-- The morphism `relocalizeBaseHom` is the identity on points of schemes. -/
theorem schemePoint_map_relocalizeBaseHom {U' : BigFppfOver B S hS} {ψ : U'.left ⟶ B.obj hW}
    (hψ : ψ ≫ h = U'.hom) (q : FieldValuedPoint B S hS (yoneda.obj U')) :
    schemePoint B S hS ((Over.map h).obj (Over.mk ψ))
        (FieldValuedPoint.map B S hS (yoneda.obj U')
          (yoneda.map (relocalizeBaseHom B W S hW hS h hψ)) q) =
      schemePoint B S hS U' q := by
  have hid : (BigFppfOver.toScheme B S hS).map (relocalizeBaseHom B W S hW hS h hψ) = 𝟙 _ := by
    have hleft : B.inclusion.map (relocalizeBaseHom B W S hW hS h hψ).left = 𝟙 _ := by
      rw [relocalizeBaseHom_left]
      exact B.inclusion.map_id _
    exact hleft
  exact (schemePoint_map_yoneda ..).trans congr($hid (schemePoint B S hS U' q))

/-- A set of points of `Λ_h F` is open if and only if its preimage in the points of `F` is open. -/
theorem isOpen_pointsRelocalize_iff
    (V : Set (points B S hS ((OverShriek.relocalizePresheafFunctor h).obj F))) :
    @IsOpen _ (pointTopology B S hS _) V ↔
      @IsOpen _ (pointTopology B W hW F) (pointsRelocalize B W S hW hS h F ⁻¹' V) := by
  rw [isOpen_pointTopology_iff, isOpen_pointTopology_iff]
  constructor
  · intro hV U a
    obtain ⟨V₀, hV₀open, hV₀⟩ := hV ((Over.map h).obj U) (relocalizeChart B W S hW hS h a)
    refine ⟨V₀, hV₀open, fun p ↦ ?_⟩
    have hp := hV₀ (FieldValuedPoint.relocalizeRep B W S hW hS h U p)
    rw [Set.mem_preimage, pointsMap_class,
      class_map_relocalizeChart_relocalizeRep B W S hW hS h U a p] at hp
    rwa [Set.mem_preimage, Set.mem_preimage, pointsMap_class, pointsRelocalize_class,
      ← schemePoint_relocalizeRep B W S hW hS h U p]
  · intro hV U' a'
    obtain ⟨ψ, hψ, a, hae⟩ := exists_relocalizeChart B W S hW hS h U' a'
    obtain ⟨V₀, hV₀open, hV₀⟩ := hV (Over.mk ψ) a
    refine ⟨V₀, hV₀open, fun q ↦ ?_⟩
    have hq := hV₀ (FieldValuedPoint.derelocalizeRep B W S hW hS h (Over.mk ψ)
      (FieldValuedPoint.map B S hS (yoneda.obj U')
        (yoneda.map (relocalizeBaseHom B W S hW hS h hψ)) q))
    rw [Set.mem_preimage, Set.mem_preimage, pointsMap_class, pointsRelocalize_class,
      class_relocalize_map_derelocalizeRep B W S hW hS h (Over.mk ψ) a,
      schemePoint_derelocalizeRep, schemePoint_map_relocalizeBaseHom] at hq
    rwa [Set.mem_preimage, pointsMap_class, hae, FieldValuedPoint.map_comp]

/-- The map `pointsRelocalize` is closed. -/
theorem isClosedMap_pointsRelocalize :
    @IsClosedMap _ _ (pointTopology B W hW F)
      (pointTopology B S hS ((OverShriek.relocalizePresheafFunctor h).obj F))
      (pointsRelocalize B W S hW hS h F) := by
  let _ := pointTopology B W hW F
  let _ := pointTopology B S hS ((OverShriek.relocalizePresheafFunctor h).obj F)
  intro C hC
  rw [← isOpen_compl_iff,
    ← Set.image_compl_eq (pointsRelocalize_bijective B W S hW hS h F),
    isOpen_pointsRelocalize_iff,
    Set.preimage_image_eq _ (pointsRelocalize_injective B W S hW hS h F)]
  exact hC.isOpen_compl

/-- The map `pointsRelocalize` is continuous. -/
theorem continuous_pointsRelocalize :
    @Continuous _ _ (pointTopology B W hW F)
      (pointTopology B S hS ((OverShriek.relocalizePresheafFunctor h).obj F))
      (pointsRelocalize B W S hW hS h F) :=
  continuous_def.2 fun _ hV ↦ (isOpen_pointsRelocalize_iff B W S hW hS h F _).1 hV

end Space

end AlgebraicGeometry
