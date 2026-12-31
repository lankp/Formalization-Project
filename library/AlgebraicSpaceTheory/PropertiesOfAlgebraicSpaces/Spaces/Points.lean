/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Points.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.Schemes.Points.FieldValued

/-!
# Points of an algebraic space

A point of a presheaf `F` on the big fppf site of `S` is an equivalence class of sections of `F`
over spectra of fields.  Two sections are equivalent when they have a common field-valued extension.
For an algebraic space these are its points; the axioms of algebraic spaces are not used.

## Main definitions

* `AlgebraicGeometry.Space.FieldValuedPoint`: a field whose spectrum lies in the site, a morphism
  from it to `S`, and a section of `F` over it.
* `AlgebraicGeometry.Space.FieldValuedPoint.HasCommonExtension`: two field-valued points have a
  common extension.
* `AlgebraicGeometry.Space.points`: the set of points $|F|$.
* `AlgebraicGeometry.Space.pointsMap`: the map on points of a morphism of presheaves.
* `AlgebraicGeometry.Space.toSchemeFieldValuedPoint`: a field-valued point of a represented
  presheaf, as one of the scheme.

## Main results

* `AlgebraicGeometry.Space.FieldValuedPoint.hasCommonExtension_equivalence`: having a common
  extension is an equivalence relation.
* `AlgebraicGeometry.Space.FieldValuedPoint.class_eq_class_iff`: two field-valued points define the
  same point exactly when they have a common extension.

## Implementation notes

The site has a bound on the size of its objects.  The common extension of two extensions of a field
$M$ is a residue field of their fibre product over $\operatorname{Spec} M$, whose size is bounded by
theirs, so its spectrum lies in the site.

## References

* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

/-! ### Amalgamating two field extensions inside the site -/

/-- A nontrivial commutative ring has a ring homomorphism to a field of no larger cardinality. -/
theorem exists_field_ringHom_of_nontrivial (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (K : Type u) (_ : Field K), Nonempty (R →+* K) ∧ #K ≤ max ℵ₀ #R := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have := hm
  exact ⟨R ⧸ m, Ideal.Quotient.field m, ⟨Ideal.Quotient.mk m⟩,
    (mk_le_of_surjective (Ideal.Quotient.mk_surjective (I := m))).trans (le_max_right _ _)⟩

/-- A nonempty affine scheme in a big fppf site receives a morphism from the spectrum of a field
which lies in the site. -/
theorem exists_fieldSpec_of_isAffine (B : BigFppfSite.{u}) (P : Scheme.{u}) [IsAffine P]
    (x : P) (hP : B.Contains P) :
    ∃ (K : Type u) (_ : Field K), ∃ _ : B.Contains (Spec (.of K)),
      Nonempty (Spec (.of K) ⟶ P) := by
  have : Nontrivial Γ(P, (⊤ : P.Opens)) :=
    (P.presheaf.germ ⊤ x trivial).hom.domain_nontrivial
  obtain ⟨K, instK, ⟨φ⟩, hcard⟩ := exists_field_ringHom_of_nontrivial Γ(P, (⊤ : P.Opens))
  refine ⟨K, instK, ?_, ⟨Spec.map (CommRingCat.ofHom φ) ≫ P.isoSpec.inv⟩⟩
  refine lt_of_le_of_lt ?_ hP
  rw [Scheme.size_Spec]
  calc max ℵ₀ #K ≤ max ℵ₀ (max ℵ₀ #Γ(P, (⊤ : P.Opens))) := max_le_max le_rfl hcard
    _ = max ℵ₀ #Γ(P, (⊤ : P.Opens)) := by rw [← max_assoc, max_self]
    _ ≤ P.size := max_le P.aleph0_le_size (P.mk_sections_le_size ⟨⊤, isAffineOpen_top P⟩)

/-- Two morphisms from spectra of fields in a big fppf site to the spectrum of a field have a common
extension by the spectrum of a field in the site. -/
theorem exists_fieldSpec_common (B : BigFppfSite.{u}) {K L M : Type u}
    [Field K] [Field L] [Field M]
    (hK : B.Contains (Spec (.of K))) (hL : B.Contains (Spec (.of L)))
    (a : Spec (.of K) ⟶ Spec (.of M)) (b : Spec (.of L) ⟶ Spec (.of M)) :
    ∃ (Ω : Type u) (_ : Field Ω), ∃ _ : B.Contains (Spec (.of Ω)),
      ∃ (ca : Spec (.of Ω) ⟶ Spec (.of K)) (cb : Spec (.of Ω) ⟶ Spec (.of L)),
        ca ≫ a = cb ≫ b := by
  have hsurj : Surjective a := ⟨fun _ ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have hsnd : Surjective (pullback.snd a b) := inferInstance
  obtain ⟨x, -⟩ := hsnd.surj (Classical.arbitrary (Spec (CommRingCat.of L)))
  obtain ⟨Ω, instΩ, hΩ, ⟨w⟩⟩ :=
    exists_fieldSpec_of_isAffine B (pullback a b) x (Scheme.size_pullback_lt a b hK hL)
  refine ⟨Ω, instΩ, hΩ, w ≫ pullback.fst a b, w ≫ pullback.snd a b, ?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition]

/-! ### Field-valued points -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- A representative of a point of a presheaf over `S`: a section over the spectrum of a field in
the site. -/
structure FieldValuedPoint where
  /-- The field of definition. -/
  carrier : Type u
  /-- The field structure. -/
  [field : Field carrier]
  /-- The spectrum of the field lies in the site. -/
  contained : B.Contains (Spec (.of carrier))
  /-- The structure morphism to the base. -/
  toBase : Spec (.of carrier) ⟶ S
  /-- The section of the presheaf. -/
  value : F.obj (Opposite.op (Over.mk
    (⟨toBase⟩ : B.obj contained ⟶ B.obj hS)))

attribute [instance] FieldValuedPoint.field

namespace FieldValuedPoint

/-- The object of the big fppf site over `S` underlying a field-valued point. -/
@[implicit_reducible] noncomputable def siteObject (p : FieldValuedPoint B S hS F) :
    BigFppfOver B S hS :=
  Over.mk (⟨p.toBase⟩ : B.obj p.contained ⟶ B.obj hS)

/-- A field-valued point `p` dominates `q` if its section is the restriction of that of `q` along a
morphism over `S`. -/
def Dominates (p q : FieldValuedPoint B S hS F) : Prop :=
  ∃ f : p.siteObject ⟶ q.siteObject, F.map f.op q.value = p.value

/-- Two field-valued points have a common field-valued extension. -/
def HasCommonExtension (p q : FieldValuedPoint B S hS F) : Prop :=
  ∃ r : FieldValuedPoint B S hS F,
    Dominates B S hS F r p ∧ Dominates B S hS F r q

/-- Every field-valued point dominates itself. -/
theorem dominates_refl (p : FieldValuedPoint B S hS F) :
    Dominates B S hS F p p :=
  ⟨𝟙 p.siteObject, by simp⟩

/-- Common extension is reflexive. -/
theorem hasCommonExtension_refl (p : FieldValuedPoint B S hS F) :
    HasCommonExtension B S hS F p p :=
  ⟨p, dominates_refl B S hS F p, dominates_refl B S hS F p⟩

/-- Common extension is symmetric. -/
theorem hasCommonExtension_symm {p q : FieldValuedPoint B S hS F}
    (h : HasCommonExtension B S hS F p q) :
    HasCommonExtension B S hS F q p :=
  Exists.imp (fun _ ↦ And.symm) h

/-- The image of a field-valued point under a morphism of presheaves. -/
noncomputable def map {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (α : F ⟶ G) (p : FieldValuedPoint B S hS F) :
    FieldValuedPoint B S hS G where
  carrier := p.carrier
  field := p.field
  contained := p.contained
  toBase := p.toBase
  value := α.app (Opposite.op (p.siteObject)) p.value

/-- A morphism of presheaves preserves domination. -/
private theorem dominates_map {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (α : F ⟶ G)
    {r p : FieldValuedPoint B S hS F} (h : Dominates B S hS F r p) :
    Dominates B S hS G (map B S hS F α r) (map B S hS F α p) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, ?_⟩
  change G.map f.op (α.app _ p.value) = α.app _ r.value
  rw [← hf]
  simpa only [siteObject, types_comp_apply] using
    (congrArg (fun k ↦ k p.value) (α.naturality f.op)).symm

/-- A morphism of presheaves preserves common extensions. -/
theorem hasCommonExtension_map
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (α : F ⟶ G) {p q : FieldValuedPoint B S hS F}
    (h : HasCommonExtension B S hS F p q) :
    HasCommonExtension B S hS G (map B S hS F α p) (map B S hS F α q) := by
  obtain ⟨r, hp, hq⟩ := h
  exact ⟨map B S hS F α r, dominates_map B S hS F α hp, dominates_map B S hS F α hq⟩

end FieldValuedPoint

/-- The set of points of a presheaf on the big fppf site of `S`: the classes of its field-valued
points. -/
@[stacks 03BU "set of points"]
abbrev points : Type (u + 1) :=
  Quot (FieldValuedPoint.HasCommonExtension B S hS F)

/-- The point which a field-valued point represents. -/
abbrev FieldValuedPoint.class (p : FieldValuedPoint B S hS F) :
    points B S hS F := Quot.mk _ p

/-- Having a common extension is transitive. -/
@[stacks 03BU "equivalence of field-valued points"]
theorem FieldValuedPoint.hasCommonExtension_trans
    {p q r : FieldValuedPoint B S hS F}
    (hpq : FieldValuedPoint.HasCommonExtension B S hS F p q)
    (hqr : FieldValuedPoint.HasCommonExtension B S hS F q r) :
    FieldValuedPoint.HasCommonExtension B S hS F p r := by
  obtain ⟨s, ⟨fp, hfp⟩, ⟨fq, hfq⟩⟩ := hpq
  obtain ⟨t, ⟨gq, hgq⟩, ⟨gr, hgr⟩⟩ := hqr
  have hsa : fq.left.hom ≫ q.toBase = s.toBase := congrArg (fun k ↦ k.hom) (Over.w fq)
  have htb : gq.left.hom ≫ q.toBase = t.toBase := congrArg (fun k ↦ k.hom) (Over.w gq)
  obtain ⟨Ω, instΩ, hΩ, ca, cb, key⟩ :=
    exists_fieldSpec_common B (K := s.carrier) (L := t.carrier) (M := q.carrier)
      s.contained t.contained fq.left.hom gq.left.hom
  have hbase : cb ≫ t.toBase = ca ≫ s.toBase := by
    rw [← htb, ← hsa, ← Category.assoc, ← Category.assoc, key]
  let σ : (Over.mk (⟨ca ≫ s.toBase⟩ : B.obj hΩ ⟶ B.obj hS) : BigFppfOver B S hS) ⟶
      s.siteObject := Over.homMk (⟨ca⟩ : B.obj hΩ ⟶ B.obj s.contained) (by ext; rfl)
  let τ : (Over.mk (⟨ca ≫ s.toBase⟩ : B.obj hΩ ⟶ B.obj hS) : BigFppfOver B S hS) ⟶
      t.siteObject := Over.homMk (⟨cb⟩ : B.obj hΩ ⟶ B.obj t.contained) (by ext; exact hbase)
  have hcomm : σ ≫ fq = τ ≫ gq := by
    ext
    exact key
  refine ⟨{ carrier := Ω, contained := hΩ, toBase := ca ≫ s.toBase,
            value := F.map σ.op s.value }, ⟨σ ≫ fp, ?_⟩, ⟨τ ≫ gr, ?_⟩⟩
  · rw [op_comp, F.map_comp, types_comp_apply, hfp]
  · rw [op_comp, F.map_comp, types_comp_apply, hgr, ← hgq, ← hfq]
    simpa using congrArg (fun k ↦ F.map k.op q.value) hcomm.symm

/-- Having a common extension is an equivalence relation. -/
theorem FieldValuedPoint.hasCommonExtension_equivalence :
    Equivalence (FieldValuedPoint.HasCommonExtension B S hS F) :=
  ⟨FieldValuedPoint.hasCommonExtension_refl B S hS F,
    FieldValuedPoint.hasCommonExtension_symm B S hS F,
    FieldValuedPoint.hasCommonExtension_trans B S hS F⟩

/-- Two field-valued points define the same point exactly when they are related by the equivalence
closure of having a common extension. -/
theorem FieldValuedPoint.class_eq_class_iff_eqvGen
    (p q : FieldValuedPoint B S hS F) :
    p.class B S hS F = q.class B S hS F ↔
      Relation.EqvGen (FieldValuedPoint.HasCommonExtension B S hS F) p q :=
  Quot.eq

/-- Two field-valued points define the same point exactly when they have a common extension. -/
@[stacks 03BU "equality of points"]
theorem FieldValuedPoint.class_eq_class_iff
    (p q : FieldValuedPoint B S hS F) :
    p.class B S hS F = q.class B S hS F ↔
      FieldValuedPoint.HasCommonExtension B S hS F p q :=
  (FieldValuedPoint.class_eq_class_iff_eqvGen B S hS F p q).trans
    (Equivalence.eqvGen_iff (FieldValuedPoint.hasCommonExtension_equivalence B S hS F))

/-- Two field-valued points with a common extension define the same point. -/
theorem FieldValuedPoint.class_eq_class_of_hasCommonExtension
    {p q : FieldValuedPoint B S hS F}
    (h : FieldValuedPoint.HasCommonExtension B S hS F p q) :
    p.class B S hS F = q.class B S hS F := Quot.sound h

/-- The map on points induced by a morphism of presheaves. -/
noncomputable def pointsMap {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (α : F ⟶ G) : points B S hS F → points B S hS G :=
  Quot.map (FieldValuedPoint.map B S hS F α)
    (fun _ _ h ↦ FieldValuedPoint.hasCommonExtension_map B S hS F α h)

/-- The map on points sends the class of a field-valued point to the class of its image. -/
@[simp]
theorem pointsMap_class {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (α : F ⟶ G) (p : FieldValuedPoint B S hS F) :
    pointsMap B S hS F α (p.class B S hS F) =
      (FieldValuedPoint.map B S hS F α p).class B S hS G := rfl

/-- The identity of a presheaf is the identity on field-valued points. -/
@[simp]
theorem FieldValuedPoint.map_id (p : FieldValuedPoint B S hS F) :
    FieldValuedPoint.map B S hS F (𝟙 F) p = p := rfl

/-- The map on field-valued points of a composite is the composite of the maps. -/
@[simp]
theorem FieldValuedPoint.map_comp {G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (α : F ⟶ G) (β : G ⟶ H) (p : FieldValuedPoint B S hS F) :
    FieldValuedPoint.map B S hS F (α ≫ β) p =
      FieldValuedPoint.map B S hS G β (FieldValuedPoint.map B S hS F α p) := rfl

/-- The identity of a presheaf is the identity on points. -/
@[simp]
theorem pointsMap_id : pointsMap B S hS F (𝟙 F) = id := by
  funext x
  induction x using Quot.ind
  rfl

/-- The map on points of a composite is the composite of the maps on points. -/
@[simp]
theorem pointsMap_comp {G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (α : F ⟶ G) (β : G ⟶ H) :
    pointsMap B S hS F (α ≫ β) =
      pointsMap B S hS G β ∘ pointsMap B S hS F α := by
  funext x
  induction x using Quot.ind
  rfl

/-- An isomorphism of presheaves is surjective on points. -/
theorem pointsMap_surjective_of_isIso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ⟶ G)
    [IsIso e] : Function.Surjective (pointsMap B S hS F e) := by
  intro z
  refine ⟨pointsMap B S hS G (inv e) z, ?_⟩
  have h := pointsMap_comp B S hS G (inv e) e
  rw [IsIso.inv_hom_id, pointsMap_id] at h
  exact (congrFun h z).symm

/-- The points of the image of a monomorphism of presheaves are the image of its map on points. -/
theorem range_pointsMap_ι_range {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    [Mono f] :
    Set.range (pointsMap B S hS (Subfunctor.range f).toFunctor (Subfunctor.range f).ι) =
      Set.range (pointsMap B S hS F f) := by
  have hcomp : pointsMap B S hS F f =
      pointsMap B S hS (Subfunctor.range f).toFunctor (Subfunctor.range f).ι ∘
        pointsMap B S hS F (Subfunctor.toRange f) := by
    rw [← pointsMap_comp, Subfunctor.toRange_ι]
  rw [hcomp, Set.range_comp,
    (pointsMap_surjective_of_isIso B S hS (Subfunctor.toRange f)).range_eq, Set.image_univ]

/-- A containment of subfunctors gives a containment of their point sets. -/
theorem range_pointsMap_ι_subset_of_le {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U V : Subfunctor F} (h : U ≤ V) :
    Set.range (pointsMap B S hS U.toFunctor U.ι) ⊆
      Set.range (pointsMap B S hS V.toFunctor V.ι) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨pointsMap B S hS U.toFunctor (Subfunctor.homOfLe h) x, ?_⟩
  rw [← Function.comp_apply (f := pointsMap B S hS V.toFunctor V.ι), ← pointsMap_comp,
    Subfunctor.homOfLe_ι]

/-- A field-valued point of the presheaf represented by `U`, as a field-valued point of the scheme
`U`. -/
noncomputable def toSchemeFieldValuedPoint (U : BigFppfOver B S hS)
    (p : FieldValuedPoint B S hS (yoneda.obj U)) :
    AlgebraicGeometry.FieldValuedPoint ((BigFppfOver.toScheme B S hS).obj U) where
  carrier := p.carrier
  field := p.field
  map := B.inclusion.map p.value.left

end AlgebraicGeometry.Space

end
