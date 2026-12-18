import Mathlib.Algebra.Quandle
import Mathlib.SetTheory.Cardinal.NatCard


/-!
Associativity of the ordinary tensor product of generalized Legendrian racks
广义勒让德 rack 的普通张量积结合性

Lực Ta, arXiv:2504.12671v4, §7(7), associativity question for GLR.
In GLR, does the ordinary tensor of Definition 6.1 possess a natural
isomorphism between the two bracketings on all triples of objects?

Lực Ta，arXiv:2504.12671v4，第 7 节第 (7) 问中关于 GLR 的结合性问题。
在 GLR 中，定义 6.1 的普通张量积是否对所有对象三元组
给出两个加括号方式之间的自然同构？
-/

open scoped Quandles

/-- A small rack with Ta's GL-structure. For Rack the unary operation is the identity. -/
structure TaObject (gl : Bool) where
  carrier : Type
  rack : Rack carrier
  unary : carrier ≃ carrier
  map_unary : ∀ a b, unary (@Shelf.act carrier rack.toShelf a b) =
    @Shelf.act carrier rack.toShelf (unary a) (unary b)
  commute_unary : ∀ a b, unary (@Shelf.act carrier rack.toShelf a b) =
    @Shelf.act carrier rack.toShelf a (unary b)
  unary_eq_id : gl = false → ∀ a, unary a = a

variable {gl : Bool}

instance (A : TaObject gl) : Rack A.carrier := A.rack

abbrev TaHom (A B : TaObject gl) :=
  {f : A.carrier →◃ B.carrier // ∀ a, f (A.unary a) = B.unary (f a)}

/-- Both slices are homomorphisms in the chosen category. -/
structure TaBihom (A B X : TaObject gl) where
  toFun : A.carrier → B.carrier → X.carrier
  map_left : ∀ a a' b, toFun (a ◃ a') b = toFun a b ◃ toFun a' b
  map_right : ∀ a b b', toFun a (b ◃ b') = toFun a b ◃ toFun a b'
  unary_left : ∀ a b, toFun (A.unary a) b = X.unary (toFun a b)
  unary_right : ∀ a b, toFun a (B.unary b) = X.unary (toFun a b)

/-- Proposition 6.5 characterizes the ordinary tensor in Definition 6.1. -/
structure TaTensor (A B P : TaObject gl) where
  pure : TaBihom A B P
  universal : ∀ (X : TaObject gl) (f : TaBihom A B X),
    ∃! g : TaHom P X, ∀ a b, g.val (pure.toFun a b) = f.toFun a b

/-- A choice of representing object and pure map for every pair. -/
structure TaTensorProduct (gl : Bool) where
  obj : TaObject gl → TaObject gl → TaObject gl
  tensor : ∀ A B, TaTensor A B (obj A B)

/-- The universal property specifies the induced tensor map by its pure values. -/
def TaTensorMap (T : TaTensorProduct gl) {A B C D : TaObject gl}
    (f : TaHom A C) (g : TaHom B D) (h : TaHom (T.obj A B) (T.obj C D)) : Prop :=
  ∀ a b, h.val ((T.tensor A B).pure.toFun a b) =
    (T.tensor C D).pure.toFun (f.val a) (g.val b)

/-- The naturality equation is tested against the induced maps on both bracketings. -/
def TaHasAssociator (gl : Bool) : Prop :=
  ∃ (T : TaTensorProduct gl)
    (α : ∀ A B C, TaHom (T.obj A (T.obj B C)) (T.obj (T.obj A B) C)),
    (∀ A B C, Function.Bijective (α A B C).val) ∧
    ∀ (A B C A' B' C' : TaObject gl)
      (f : TaHom A A') (g : TaHom B B') (h : TaHom C C')
      (fg : TaHom (T.obj A B) (T.obj A' B'))
      (gh : TaHom (T.obj B C) (T.obj B' C'))
      (leftMap : TaHom (T.obj (T.obj A B) C) (T.obj (T.obj A' B') C'))
      (rightMap : TaHom (T.obj A (T.obj B C)) (T.obj A' (T.obj B' C'))),
      TaTensorMap T f g fg → TaTensorMap T g h gh →
      TaTensorMap T fg h leftMap → TaTensorMap T f gh rightMap →
      ∀ x, leftMap.val ((α A B C).val x) = (α A' B' C').val (rightMap.val x)

/-- Is the ordinary tensor associative in GLR?
普通张量积是否在 GLR 中具有结合性？ -/
def wishpool_target_prop : Prop := TaHasAssociator true
