---
title: JML Tutorial - Exercises - Inheriting Specifications
---
# Inheriting Specifications Exercises:
## [Inheriting Specifications Tutorial](https://www.openjml.org/tutorial/InheritingSpecifications)

## **Question 1**

a. Yes, in JML all subclasses are automatically behavioral subtypes. However, note that `PositivePoint` cannot be correctly implemented with these added invariants, due to the impossibility of implementing the `setX` and `setY` methods correctly (with the inherited preconditions of `true` that does not restrict the coordinates to be positive).

b. No, these inherited implementations of `setX` and `setY` are not correct, since they may be used with the specification given in `Point`, which allows a negative number to be used as an argument, which would violate the invariants of `PositivePoint`. If one tries to add preconditions to these methods (requiring that the argument be positive) as another specification case for such a method, then the problem is that in JML such preconditions are disjoined (with `||`) to the existing precondition, showing that clients that use those methods may continue to use them as if the receivers were points. However, since the specification case inherited from `Point` allows a negative argument for these methods (since the implicit precondition is `true`), and ensures that such an argument becomes the new coordinate, so it is impossible to correctly implement such a method. This shows that one must plan ahead for subtyping in such cases (e.g., by allowing an exception to be thrown in the specification of the supertype).

Note that JML does not check that the inherited implementations are correct, so no verification errors occur when verifying `PositivePoint`.

c. Java code that would demonstrate the problem is as follows.

```
        PositivePoint pp = new PositivePoint(3,4);
        pp.setX(-3);
```

The call `pp.setX(-3)` satisfies the precondition specified for `setX` in `Point`, but either the postcondition of that specification (for `setX` in `Point`) or the (first) invariant in `PositivePoint` will be violated in the inherited code for `setX`.

## **Question 2**
One solution to this exercise is as follows. Since the `setAge` method is an added method, its specification does not need to start with `also`. However, this interface inherits the model field `age` from the super-interface `Age`. This solution uses `normal_behavior` to emphasize that when the precondition is true, no exception can be thrown. This behavior is implicitly `public` because the method is public (and the specification is also in an interface).

```Java
{% include_relative NormalSetAge.java %}
```

## **Question 3**
One solution to this exercise is as follows, which leaves the inherited model field `age` unchanged upon receiving an argument that is (strictly) less than the value of `age`.

```Java
{% include_relative ExceptionalSetAge.java %]
```

## **Question 4**
One solution to this is as follows.  

```Java
{% include_relative Gendered.java %}
```

As the exercise states, the model instance field `gender` has type `String`. This allows the gender to be `"female"`, or other genders such as `"male"` (or for nouns in gendered languages, something like `"neuter"`).

The method `isFemale()` is `spec_pure` which allows it to be used in specifications (e.g., during runtime assertion checking). See [the discussion about pure methods in the tutorial about method specifications](https://openjml.org/tutorial/MethodsInSpecifications) for more about this topic.

## **Question 5**
One solution is the following class.

```Java
{% include_relative Animal.java %}
```

Note how the protected model field is represented using a protected represents clause. 

## **Question 6**
One solution is the following class.

```Java
{% include_relative Human.java %}
```

This exercise shows that a subtype may add additional fields to a datagroup, in this case the model field `discount` was added to the datagroup `age`. In addition, each model field names a datagroup, and so the concrete field, `_discount` that represents that model field must be added to that datagroup, as `_discount` is added to the datagroup `discount`, which makes it implicitly part of the datagroup `age`, and so `_discount` becomes assignable in the `setAge` method.

Also note that the additional specification case for the method `setAge` begins with `also` and makes a super call to the superclass's `setAge` method. When that super call throws an exception, then the code given will pass along the exception to the caller of the method.

## **Question 7**
One solution is as follows.

```Java
{% include_relative Tortoise.java %}
```

This exercise shows that preconditions can be further weakened in a subtype, as is done in the `setAge` method of `Tortoise`. Note that the added specification case for `setAge` still does not preclude older animals, nor does the code.

Note that the method setAge cannot simply be inherited, because the precondition of the method `setAge` in the class `Animal` has a different precondition, and that precondition must be weakened in the implementation in `Tortoise`.

## **Question 8**
One way to specify an interface like `Gendered` but with an `equals` method that allows for other attributes (aside from the gender) to be taken into account is to say that when the genders are different, then the `equals` method must return false. This has the advantage of allowing other attributes of an object to be considered, while requiring comparison of the genders.  This is shown in the following.

```
{% include_relative GenderedWithEquals.java %}
```

Note that, in Java, the `equals` method takes a possibly null `Object` argument. The specification ensures that when the argument has the type `GenderedWithEquals`, then it returns false the argument is a `GenderedWithEquals` object with a different gender.
However, this cannot be strengthened to say that when the genders are equal, then the method must return `true`, because doing that would prohibit considering other attributes, such as the object's age.

Also recall that Java's `instanceof` operator returns false if its left-hand argument is null. Thus, when `obj instanceof GenderedWithEquals` is true, we know that `obj` must not be null, and so a cast will work.

## Advanced Exercises

## **Question 9**
One solution is the following.

{% include_relative AnimalWithEquals.java %}

Note the implementation of the `equals` method in this class. It checks that the argument is also an `AnimalWithEquals` and that both the gender and the age match, and returns `false` if either one does not match. This allows the method to be inherited by subtypes that add more fields and would also need to check those fields.

## **Question 10**
One solution is the following.

```Java
{% include_relative ExceptionalSetAge2.java %}
```

Since this behavior specification is in an interface, it has public visibility and thus does not need to be use the modifier `public` (although that is allowed).  It would also be possible to specify a postcondition (for example `age == \old(age)` would work), but the default of `true` suffices in this case, because of the specified frame. However, one should not specify the method as `pure`, because `pure` applies to the entire method and not just one specification case.

## **Question 11**
A class that is similar to `Animal`, called `Animal2` below, inherits from the above interface `ExceptionalSetAge2`. Notice that in the implementation of `setAge` obeys both specifications of the method `setAge`.

```Java
{% include_relative Animal2.java %}
```

A class like `Human` that inherits from the `Animal2` class above is the following.

```Java
{% include_relative Human2.java %}
```

Notice that the implementation of `setAge` in `Human2` cannot just make a super call, as such a call `super.setAge(a)` would simply return to the code of `setAge` in `Human2`, whereas in the class `Human` that call would throw an exception. It is thus necessary to prevent an assignment to `_discount` (which is in the datagroup `age`) by returning when the argument `a` is strictly less than `_age`.
