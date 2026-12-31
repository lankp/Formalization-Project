/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCompactExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.OrderedOpenCover

/-!
# Extending a functor from the quasi-compact schemes to all schemes

A functor `Φ : Schᵒᵖ ⥤ Sets` given on quasi-compact schemes is extended to a scheme `T` by

  `Φ^qc(T) = lim_{V ⊆ T quasi-compact open} Φ(V)`,

as for the functors that `Proj` represents ([Stacks, Tags 01NC and 01NY]). If a scheme `X`
represents `Φ` on quasi-compact schemes, it represents the extension.

## Main definitions

* `AlgebraicGeometry.Scheme.QcExtension`: the extension, as families indexed by all morphisms
  `W ⟶ T` out of a quasi-compact scheme.
* `AlgebraicGeometry.Scheme.QcOpenExtension`: the extension, as families indexed by the
  quasi-compact opens of `T`.
* `AlgebraicGeometry.Scheme.QcExtension.functor`: the extension as a functor.
* `AlgebraicGeometry.Scheme.QcClassifying`: bijections `Φ(W) ≃ Mor(W, X)` for the quasi-compact
  schemes `W`, natural in `W`.

## Main results

* `AlgebraicGeometry.Scheme.exists_compactOpen_factorization`: a morphism out of a quasi-compact
  scheme factors through a quasi-compact open of its target.
* `AlgebraicGeometry.Scheme.QcExtension.equivQcOpen`: the two forms of the extension agree.
* `AlgebraicGeometry.Scheme.QcExtension.equivObj`: on a quasi-compact scheme the extension is `Φ`.
* `AlgebraicGeometry.Scheme.QcClassifying.representableBy`: a scheme that represents `Φ` on
  quasi-compact schemes represents the extension.

## Implementation notes

The image of a quasi-compact open under a morphism `T' ⟶ T` need not be open. With families indexed
by all morphisms out of quasi-compact schemes the functoriality in `T` is a reindexing.

## References

* [Stacks Project, Tag 01NC](https://stacks.math.columbia.edu/tag/01NC)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u v

namespace AlgebraicGeometry.Scheme

variable {T T' T'' W W' : Scheme.{u}}

/-! ### Factoring a morphism out of a quasi-compact scheme -/

/-- A morphism out of a quasi-compact scheme factors through a member of a directed open cover of
its target. -/
theorem exists_factorization_of_directed {ι : Type*} [Nonempty ι] {U : ι → T.Opens}
    (hU : IsOpenCover U) (hdir : Directed (· ≤ ·) U) [CompactSpace W] (g : W ⟶ T) :
    ∃ (i : ι) (h : W ⟶ (U i).toScheme), h ≫ (U i).ι = g := by
  classical
  have hcov : Set.range g ⊆ ⋃ i, ((U i : T.Opens) : Set T) := by
    rw [hU.iSup_set_eq_univ]
    exact Set.subset_univ _
  obtain ⟨t, ht⟩ := (isCompact_range (Scheme.Hom.continuous g)).elim_finite_subcover
    (fun i ↦ ((U i : T.Opens) : Set T)) (fun i ↦ (U i).2) hcov
  obtain ⟨i, hi⟩ := hdir.finset_le t
  have hsub : Set.range g ⊆ Set.range (U i).ι := by
    rw [Scheme.Opens.range_ι]
    exact ht.trans (Set.iUnion₂_subset fun j hj ↦ hi j hj)
  exact ⟨i, IsOpenImmersion.lift _ g hsub, IsOpenImmersion.lift_fac _ _ _⟩

/-- A scheme has a quasi-compact open, the empty one. -/
instance nonempty_compactOpens : Nonempty T.CompactOpens :=
  ⟨⟨⊥, by rw [Opens.coe_bot]; exact isCompact_empty⟩⟩

/-- A morphism out of a quasi-compact scheme factors through a quasi-compact open of its target. -/
theorem exists_compactOpen_factorization [CompactSpace W] (g : W ⟶ T) :
    ∃ (V : T.Opens) (_ : IsCompact (V : Set T)) (h : W ⟶ V.toScheme), h ≫ V.ι = g := by
  obtain ⟨V, h, hfac⟩ := exists_factorization_of_directed
    (U := fun V : T.CompactOpens ↦ (V : T.Opens)) (isOpenCover_compactOpens T)
    (fun V V' ↦ ⟨⟨V ⊔ V', by rw [Opens.coe_sup]; exact V.2.union V'.2⟩,
      le_sup_left, le_sup_right⟩) g
  exact ⟨V.1, V.2, h, hfac⟩

/-- A factorization of a morphism `g : W ⟶ T` through a quasi-compact open of `T`. -/
structure CompactOpenFactorization (g : W ⟶ T) where
  /-- The quasi-compact open of the target. -/
  opens : T.Opens
  /-- It is quasi-compact. -/
  isCompact_opens : IsCompact (opens : Set T)
  /-- The morphism into it. -/
  hom : W ⟶ opens.toScheme
  /-- Followed by the inclusion it is the given morphism. -/
  fac : hom ≫ opens.ι = g

/-- A morphism out of a quasi-compact scheme has a factorization through a quasi-compact open of its
target. -/
theorem nonempty_compactOpenFactorization [CompactSpace W] (g : W ⟶ T) :
    Nonempty (CompactOpenFactorization g) := by
  obtain ⟨V, hV, h, hfac⟩ := exists_compactOpen_factorization g
  exact ⟨⟨V, hV, h, hfac⟩⟩

/-- A chosen factorization of a morphism out of a quasi-compact scheme through a quasi-compact open
of its target. By `QcOpenExtension.map_val_eq` the values below do not depend on the choice. -/
def compactOpenFactorization (hW : CompactSpace W) (g : W ⟶ T) : CompactOpenFactorization g :=
  haveI := hW; (nonempty_compactOpenFactorization g).some

/-! ### The two forms of the extension -/

variable (Φ : Scheme.{u}ᵒᵖ ⥤ Type v)

/-- The extension of a functor `Φ : Schᵒᵖ ⥤ Sets` to a scheme `T`: the families of elements of
`Φ(W)`, indexed by the morphisms `W ⟶ T` out of a quasi-compact scheme `W`, that are compatible with
precomposition. By `QcExtension.equivQcOpen` it is the limit of `Φ(V)` over the quasi-compact opens
`V` of `T`. -/
structure QcExtension (T : Scheme.{u}) : Type (max (u + 1) v) where
  /-- The element of `Φ(W)` recorded at a morphism `g : W ⟶ T` out of a quasi-compact `W`. -/
  val : ∀ W : Scheme.{u}, CompactSpace W → (W ⟶ T) → Φ.obj (op W)
  /-- The recorded elements are compatible with precomposition. -/
  compat : ∀ (W W' : Scheme.{u}) (hW : CompactSpace W) (hW' : CompactSpace W') (h : W' ⟶ W)
    (g : W ⟶ T), Φ.map h.op (val W hW g) = val W' hW' (h ≫ g)

attribute [ext] QcExtension

/-- The limit of the sets `Φ(V)` over the quasi-compact opens `V` of `T`: the families of elements
that are compatible with the inclusions. -/
structure QcOpenExtension (T : Scheme.{u}) : Type (max u v) where
  /-- The element of `Φ(V)` recorded at a quasi-compact open `V ⊆ T`. -/
  val : ∀ V : T.Opens, IsCompact (V : Set T) → Φ.obj (op V.toScheme)
  /-- The recorded elements are compatible with the inclusions. -/
  compat : ∀ (V V' : T.Opens) (hV : IsCompact (V : Set T)) (hV' : IsCompact (V' : Set T))
    (h : V' ≤ V), Φ.map (T.homOfLE h).op (val V hV) = val V' hV'

attribute [ext] QcOpenExtension

/-! ### Functoriality of the extension -/

/-- The map `Φ^qc(T) → Φ^qc(T')` of a morphism `f : T' ⟶ T`: reindexing along `g ↦ g ≫ f`. -/
def QcExtension.pullback (f : T' ⟶ T) (s : QcExtension Φ T) : QcExtension Φ T' where
  val W hW g := s.val W hW (g ≫ f)
  compat W W' hW hW' h g := s.compat W W' hW hW' h (g ≫ f)

/-- The value of `QcExtension.pullback Φ f s` at `g` is the value of `s` at `g ≫ f`. -/
@[simp] theorem QcExtension.pullback_val (f : T' ⟶ T) (s : QcExtension Φ T)
    (hW : CompactSpace W) (g : W ⟶ T') :
    (QcExtension.pullback Φ f s).val W hW g = s.val W hW (g ≫ f) := rfl

/-- The pullback of the extension along the identity is the identity. -/
theorem QcExtension.pullback_id (s : QcExtension Φ T) : QcExtension.pullback Φ (𝟙 T) s = s := by
  ext W hW g
  rw [QcExtension.pullback_val, Category.comp_id]

/-- The pullback of the extension along a composition is the composition of the pullbacks. -/
theorem QcExtension.pullback_comp (f : T' ⟶ T) (f' : T'' ⟶ T') (s : QcExtension Φ T) :
    QcExtension.pullback Φ (f' ≫ f) s
      = QcExtension.pullback Φ f' (QcExtension.pullback Φ f s) := by
  ext W hW g
  rw [QcExtension.pullback_val, QcExtension.pullback_val, QcExtension.pullback_val,
    Category.assoc]

/-- The extension of `Φ` as a functor `Schᵒᵖ ⥤ Sets`. -/
def QcExtension.functor : Scheme.{u}ᵒᵖ ⥤ Type (max (u + 1) v) where
  obj T := QcExtension Φ T.unop
  map φ := TypeCat.ofHom (QcExtension.pullback Φ φ.unop)
  map_id _ := TypeCat.homEquiv.injective (funext fun s ↦ QcExtension.pullback_id Φ s)
  map_comp φ χ :=
    TypeCat.homEquiv.injective (funext fun s ↦ QcExtension.pullback_comp Φ φ.unop χ.unop s)

/-- The value of the extension at `T` is `QcExtension Φ T.unop`. -/
@[simp] theorem QcExtension.functor_obj (T : Scheme.{u}ᵒᵖ) :
    (QcExtension.functor Φ).obj T = QcExtension Φ T.unop := rfl

/-- The extension acts on morphisms by `QcExtension.pullback`. -/
@[simp] theorem QcExtension.functor_map {S T : Scheme.{u}ᵒᵖ} (φ : S ⟶ T)
    (s : QcExtension Φ S.unop) :
    (QcExtension.functor Φ).map φ s = QcExtension.pullback Φ φ.unop s := rfl

/-- On a quasi-compact scheme `T` the extension is `Φ(T)`: a family is determined by its value at
the identity. -/
def QcExtension.equivObj (T : Scheme.{u}) (hT : CompactSpace T) :
    QcExtension Φ T ≃ Φ.obj (op T) where
  toFun s := s.val T hT (𝟙 T)
  invFun x :=
    { val := fun W _ g ↦ Φ.map g.op x
      compat := fun _ _ _ _ h g ↦ by rw [op_comp, Functor.map_comp_apply] }
  left_inv s := by
    ext W hW g
    exact (s.compat T W hT hW g (𝟙 T)).trans (by rw [Category.comp_id])
  right_inv x := by
    change Φ.map (𝟙 T).op x = x
    rw [op_id, Functor.map_id_apply]

/-! ### The two forms of the extension agree -/

/-- The element that a family indexed by the quasi-compact opens gives at `g : W ⟶ T` does not
depend on the factorization of `g`. -/
theorem QcOpenExtension.map_val_eq (r : QcOpenExtension Φ T) {g : W ⟶ T}
    (c c' : CompactOpenFactorization g) :
    Φ.map c.hom.op (r.val c.opens c.isCompact_opens)
      = Φ.map c'.hom.op (r.val c'.opens c'.isCompact_opens) := by
  have hsup : IsCompact ((c.opens ⊔ c'.opens : T.Opens) : Set T) := by
    rw [Opens.coe_sup]
    exact c.isCompact_opens.union c'.isCompact_opens
  have key : ∀ (d : CompactOpenFactorization g) (hle : d.opens ≤ c.opens ⊔ c'.opens),
      Φ.map (d.hom ≫ T.homOfLE hle).op (r.val _ hsup)
        = Φ.map d.hom.op (r.val d.opens d.isCompact_opens) := by
    intro d hle
    rw [op_comp, Functor.map_comp_apply, r.compat _ _ hsup d.isCompact_opens hle]
  have hhom : c.hom ≫ T.homOfLE (le_sup_left : c.opens ≤ c.opens ⊔ c'.opens)
      = c'.hom ≫ T.homOfLE (le_sup_right : c'.opens ≤ c.opens ⊔ c'.opens) := by
    rw [← cancel_mono (f := (c.opens ⊔ c'.opens : T.Opens).ι), Category.assoc, Category.assoc,
      Scheme.homOfLE_ι, Scheme.homOfLE_ι, c.fac, c'.fac]
  rw [← key c le_sup_left, ← key c' le_sup_right, hhom]

/-- The element of `Φ(W)` that a family indexed by the quasi-compact opens gives at a morphism
`g : W ⟶ T` out of a quasi-compact scheme. -/
def QcOpenExtension.value (r : QcOpenExtension Φ T) (hW : CompactSpace W) (g : W ⟶ T) :
    Φ.obj (op W) :=
  Φ.map (compactOpenFactorization hW g).hom.op
    (r.val _ (compactOpenFactorization hW g).isCompact_opens)

/-- `QcOpenExtension.value` can be computed from every factorization of `g` through a quasi-compact
open. -/
theorem QcOpenExtension.value_eq (r : QcOpenExtension Φ T) (hW : CompactSpace W) (g : W ⟶ T)
    (c : CompactOpenFactorization g) :
    QcOpenExtension.value Φ r hW g = Φ.map c.hom.op (r.val c.opens c.isCompact_opens) :=
  QcOpenExtension.map_val_eq Φ r _ c

/-- The restriction of a family to the inclusions of the quasi-compact opens. -/
def QcExtension.toQcOpen (s : QcExtension Φ T) : QcOpenExtension Φ T where
  val V hV := s.val V.toScheme (isCompact_iff_compactSpace.mp hV) V.ι
  compat V V' hV hV' h := by
    rw [s.compat V.toScheme V'.toScheme (isCompact_iff_compactSpace.mp hV)
      (isCompact_iff_compactSpace.mp hV') (T.homOfLE h) V.ι, Scheme.homOfLE_ι]

/-- The extension of a family indexed by the quasi-compact opens to all morphisms out of
quasi-compact schemes. -/
def QcOpenExtension.toQcExtension (r : QcOpenExtension Φ T) : QcExtension Φ T where
  val W hW g := QcOpenExtension.value Φ r hW g
  compat W W' hW hW' h g := by
    rw [QcOpenExtension.value_eq Φ r hW g (compactOpenFactorization hW g),
      QcOpenExtension.value_eq Φ r hW' (h ≫ g)
        ⟨(compactOpenFactorization hW g).opens, (compactOpenFactorization hW g).isCompact_opens,
          h ≫ (compactOpenFactorization hW g).hom,
          by rw [Category.assoc, (compactOpenFactorization hW g).fac]⟩,
      op_comp, Functor.map_comp_apply]

/-- The two forms of the extension agree: restricting a family to the quasi-compact opens is a
bijection. -/
def QcExtension.equivQcOpen (T : Scheme.{u}) : QcExtension Φ T ≃ QcOpenExtension Φ T where
  toFun := QcExtension.toQcOpen Φ
  invFun := QcOpenExtension.toQcExtension Φ
  left_inv s := by
    ext W hW g
    change QcOpenExtension.value Φ (QcExtension.toQcOpen Φ s) hW g = s.val W hW g
    rw [QcOpenExtension.value_eq Φ _ hW g (compactOpenFactorization hW g)]
    exact (s.compat (compactOpenFactorization hW g).opens.toScheme W
      (isCompact_iff_compactSpace.mp (compactOpenFactorization hW g).isCompact_opens) hW
      (compactOpenFactorization hW g).hom
      (compactOpenFactorization hW g).opens.ι).trans
        (by rw [(compactOpenFactorization hW g).fac])
  right_inv r := by
    ext V hV
    change QcOpenExtension.value Φ r (isCompact_iff_compactSpace.mp hV) V.ι = r.val V hV
    rw [QcOpenExtension.value_eq Φ r (isCompact_iff_compactSpace.mp hV) V.ι
      ⟨V, hV, 𝟙 V.toScheme, Category.id_comp _⟩, op_id, Functor.map_id_apply]

/-! ### Representability of the extension -/

/-- A representation of `Φ` by `X` on the quasi-compact schemes: bijections `Φ(W) → Mor(W, X)`,
natural in `W`. -/
structure QcClassifying (X : Scheme.{u}) where
  /-- The morphism `W ⟶ X` classifying an element of `Φ(W)`, for `W` quasi-compact. -/
  hom : ∀ W : Scheme.{u}, CompactSpace W → Φ.obj (op W) → (W ⟶ X)
  /-- Naturality: the morphism classifying a restricted element is the restricted morphism. -/
  hom_map : ∀ (W W' : Scheme.{u}) (hW : CompactSpace W) (hW' : CompactSpace W') (h : W' ⟶ W)
    (x : Φ.obj (op W)), hom W' hW' (Φ.map h.op x) = h ≫ hom W hW x
  /-- Every morphism out of a quasi-compact scheme is classified by exactly one element. -/
  bijective : ∀ (W : Scheme.{u}) (hW : CompactSpace W), Function.Bijective (hom W hW)

section Representability

variable {Φ} {X : Scheme.{u}} (c : QcClassifying Φ X)

/-- The bijection `Φ(W) ≃ Mor(W, X)` for a quasi-compact scheme `W`. -/
def QcClassifying.equiv (hW : CompactSpace W) : Φ.obj (op W) ≃ (W ⟶ X) :=
  Equiv.ofBijective _ (c.bijective W hW)

/-- The bijection `QcClassifying.equiv` is the map `c.hom W hW`. -/
@[simp] theorem QcClassifying.equiv_apply (hW : CompactSpace W) (x : Φ.obj (op W)) :
    c.equiv hW x = c.hom W hW x := rfl

/-- The inverse of `QcClassifying.equiv` is natural. -/
theorem QcClassifying.map_equiv_symm (hW : CompactSpace W) (hW' : CompactSpace W')
    (h : W' ⟶ W) (φ : W ⟶ X) :
    Φ.map h.op ((c.equiv hW).symm φ) = (c.equiv hW').symm (h ≫ φ) := by
  refine (c.equiv hW').injective ?_
  rw [Equiv.apply_symm_apply]
  change c.hom W' hW' (Φ.map h.op ((c.equiv hW).symm φ)) = _
  rw [c.hom_map]
  show h ≫ c.equiv hW ((c.equiv hW).symm φ) = _
  rw [Equiv.apply_symm_apply]

/-- The morphism that classifies the value of a family at `h ≫ g` is `h` followed by the one for
`g`. -/
theorem QcClassifying.hom_val_comp (s : QcExtension Φ T) (hW : CompactSpace W)
    (hW' : CompactSpace W') (h : W' ⟶ W) (g : W ⟶ T) :
    h ≫ c.hom W hW (s.val W hW g) = c.hom W' hW' (s.val W' hW' (h ≫ g)) := by
  rw [← s.compat W W' hW hW' h g, c.hom_map]

/-- There is a unique morphism `T ⟶ X` whose restriction to each quasi-compact open classifies the
value of the family there. -/
theorem QcClassifying.existsUnique_hom (s : QcExtension Φ T) :
    ∃! φ : T ⟶ X, ∀ (V : T.Opens) (hV : IsCompact (V : Set T)),
      V.ι ≫ φ = c.hom V.toScheme (isCompact_iff_compactSpace.mp hV)
        (s.val V.toScheme (isCompact_iff_compactSpace.mp hV) V.ι) := by
  refine existsUnique_hom_of_compatible_compactOpens T _ ?_
  intro V V' hV hV' hVV'
  rw [c.hom_val_comp s (isCompact_iff_compactSpace.mp hV')
    (isCompact_iff_compactSpace.mp hV) (T.homOfLE hVV') V'.ι, Scheme.homOfLE_ι]

/-- The morphism `T ⟶ X` given by a compatible family. -/
def QcClassifying.toHom (s : QcExtension Φ T) : T ⟶ X := (c.existsUnique_hom s).choose

/-- The restriction of `c.toHom s` to a quasi-compact open `V` classifies the value of `s` at the
inclusion of `V`. -/
theorem QcClassifying.ι_comp_toHom (s : QcExtension Φ T) (V : T.Opens)
    (hV : IsCompact (V : Set T)) :
    V.ι ≫ c.toHom s = c.hom V.toScheme (isCompact_iff_compactSpace.mp hV)
      (s.val V.toScheme (isCompact_iff_compactSpace.mp hV) V.ι) :=
  (c.existsUnique_hom s).choose_spec.1 V hV

/-- A morphism `T ⟶ X` whose restriction to every quasi-compact open `V` classifies the value of `s`
at the inclusion of `V` is `c.toHom s`. -/
theorem QcClassifying.eq_toHom (s : QcExtension Φ T) (φ : T ⟶ X)
    (hφ : ∀ (V : T.Opens) (hV : IsCompact (V : Set T)), V.ι ≫ φ
      = c.hom V.toScheme (isCompact_iff_compactSpace.mp hV)
        (s.val V.toScheme (isCompact_iff_compactSpace.mp hV) V.ι)) :
    φ = c.toHom s :=
  (c.existsUnique_hom s).unique hφ (c.existsUnique_hom s).choose_spec.1

/-- For every morphism `g : W ⟶ T` out of a quasi-compact scheme, the value of `s` at `g` is
classified by `g ≫ c.toHom s`. -/
theorem QcClassifying.hom_val (s : QcExtension Φ T) (hW : CompactSpace W) (g : W ⟶ T) :
    c.hom W hW (s.val W hW g) = g ≫ c.toHom s := by
  have := hW
  obtain ⟨V, hV, h, rfl⟩ := exists_compactOpen_factorization (T := T) (W := W) g
  rw [← c.hom_val_comp s (isCompact_iff_compactSpace.mp hV) hW h V.ι, ← c.ι_comp_toHom s V hV,
    Category.assoc]

/-- The family given by a morphism `φ : T ⟶ X`: its value at `g` is the element classified by
`g ≫ φ`. -/
def QcClassifying.ofHom (φ : T ⟶ X) : QcExtension Φ T where
  val W hW g := (c.equiv hW).symm (g ≫ φ)
  compat W W' hW hW' h g := by
    rw [c.map_equiv_symm hW hW' h (g ≫ φ), Category.assoc]

/-- The value of `c.ofHom φ` at `g` is the element classified by `g ≫ φ`. -/
@[simp] theorem QcClassifying.ofHom_val (φ : T ⟶ X) (hW : CompactSpace W) (g : W ⟶ T) :
    (c.ofHom φ).val W hW g = (c.equiv hW).symm (g ≫ φ) := rfl

/-- The family of `f ≫ φ` is the pullback along `f` of the family of `φ`. -/
theorem QcClassifying.ofHom_comp (f : T' ⟶ T) (φ : T ⟶ X) :
    c.ofHom (f ≫ φ) = QcExtension.pullback Φ f (c.ofHom φ) := by
  ext W hW g
  rw [QcClassifying.ofHom_val, QcExtension.pullback_val, QcClassifying.ofHom_val, Category.assoc]

/-- The family of a morphism `φ` gives back `φ`. -/
theorem QcClassifying.toHom_ofHom (φ : T ⟶ X) : c.toHom (c.ofHom φ) = φ :=
  (c.eq_toHom (c.ofHom φ) φ fun V hV ↦
    ((c.equiv (isCompact_iff_compactSpace.mp hV)).apply_symm_apply (V.ι ≫ φ)).symm).symm

/-- The morphism of a family `s` gives back `s`. -/
theorem QcClassifying.ofHom_toHom (s : QcExtension Φ T) : c.ofHom (c.toHom s) = s := by
  ext W hW g
  rw [QcClassifying.ofHom_val, ← c.hom_val s hW g]
  exact (c.equiv hW).symm_apply_apply _

/-- The bijection `Φ^qc(T) ≃ Mor(T, X)` for an arbitrary scheme `T`. -/
def QcClassifying.classifyingEquiv (T : Scheme.{u}) : QcExtension Φ T ≃ (T ⟶ X) where
  toFun := c.toHom
  invFun := c.ofHom
  left_inv := c.ofHom_toHom
  right_inv := c.toHom_ofHom

/-- If `X` represents `Φ` on the quasi-compact schemes, `X` represents the extension of `Φ` to all
schemes. -/
def QcClassifying.representableBy : (QcExtension.functor Φ).RepresentableBy X where
  homEquiv {T} := (c.classifyingEquiv T).symm
  homEquiv_comp f g :=
    (c.ofHom_comp f g).trans (QcExtension.functor_map Φ f.op (c.ofHom g)).symm

/-- The bijection of `QcClassifying.representableBy` sends `φ` to `c.ofHom φ`. -/
@[simp] theorem QcClassifying.representableBy_homEquiv (φ : T ⟶ X) :
    c.representableBy.homEquiv φ = c.ofHom φ := rfl

end Representability

end AlgebraicGeometry.Scheme

end
