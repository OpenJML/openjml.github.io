---
title: JML Tutorial - Nullable and non-null values and types
---

Whether references to objects are null or not is an important property in Java programs, and in most other programming languages,
to the point that some languages including non-nullness as part of the type of a variable.

Like Java, JML allows you to specify whether or not the values of a type are allowed to be null. In fact, JML makes it the default that a value of reference type is never null.
In Java `nullable` and `non_null` are *type annotations* (since Java 8), 
which are annotations on types rather than on declarations.
The switch to type annotations for nullness changes the syntax of JML in ways that might be surprising to long-time JML users.

## Simple uses of non-null and nullable

At the simplest level in JML, declarations of a variable may include the JML type modifiers `non_null` or `nullable`:
```
/*@ nullable @*/ String s = ...
/*@ non_null @*/ String ss = ...
```

(Note that these annotations refer to whether the _reference_ to an object can be `null`, not to whether the string is empty, which sometimes is referred to as a "null string." An empty string would be found using a non-null reference, since the string object must exist for it to be empty.)

A `nullable` declaration means that the declared variable, such as `s` in the first example, might be null (This must be taken into account when using that variable or verifying programs that use it.)
On the other hand, a `non_null` declaration means that the declared variable, such as `ss` in the second example should never be null. For example, when `ss` is initialized or is the target of an assignment, the value it is given must be provably not null. But thereafter the values can be assumed to be non-null.
This is the default in JML; that is, if a declaration has no modifier, then the variable being declared is assumed to be non-null.

Instead of these modifiers, one can equivalently use the Java type annotations `@NonNull` or `@Nullable` (if one imports the appropriate annotation package; with JML one can use the package `org.jmlspecs.annotation`).

The above modifiers are applicable to local declarations, field declarations, formal parameter declarations, and method return type declarations.

In the following code the method `has` verifies, because `s` is by default non-null, as does method `make`, because the return value of `make` is allowed to be null.
However, both statements in `test` have verification errors, because both `ss` and the result of `make` may be null and the argument of `has`
is not allowed to be null.
```
{% include_relative T_Nullness1.java %}
```


The following shows the output of running OpenJML's ESC on the above example.

```
{% include_relative T_Nullness1.out %}
```

## Non_null and nullable as type annotations

The proper understanding of
```
/*@ non_null */ String ss = ...
```
is that the modifier applies to the type `String`, not to the value of `ss`. 
That is `ss` has type `@NonNull String`.
In fact, as a type annotation, `non_null` can be applied to any use of the type: along with the declarations mentioned above, that includes type names in cast expressions, in instanceof expressions, in type parameters, even as a modifier of a type variable --- in short, anywhere a type name is allowed, it may be modified with a type annotation. 
However, type annotations on types in the extends and implements clauses of a class declaration are meaningless and ignored; on the other hand types in such clauses do have meaning for generic type arguments.

As an example of the normal use of these type modifiers, 
consider the methods in `T_Maybe` shown below.

```
{% include_relative T_Maybe.java %}
```
The method `fetch` assumes that the argument object `o` is non-null and simply returns it, effectively casting the argument to a non-null `Object` type.
If the assumption were made into a [precondition](Preconditions), then JML would check that the argument must be non-null and would give a verification error 
at the call site, if it could be null.  However, as written, the method could simply be used to subvert the nullness checks, as the assumption is not provable.

The method `isNull` allows its argument to be null and returns `true` just when it is null. In this case it is essential to use the `nullable` type annotation on the argument to prevent complaints about some calls.

## Type annotations and arrays

Applying annotations to arrays results in some peculiar Java syntax. The difficulty is that one must distinguish between non-null array references and non-null array elements. Thus in JML
```
@NonNull String @Nullable [] s;
```
declares `s` to have the type *possibly null array of non-null String values*. That is the `@NonNull` (or equivalently `/*@ non_null */`) modifier goes with the type `String` (i.e., with the elements of the array) and the `@Nullable` goes with the array (`s` itself).

## Nullness defaults for arrays

While non-null is the overall default, that causes a problem for arrays. The standard way to create and initialize an array is as follows in Java.
```
String[] array = new String[100];
for (int i = 0; i < array.length; i++) array[i] = ...
```
However, the constructor for a new array, `new String[100]` in the above example, creates an array with null elements. 
So the type of `array` cannot be `@NonNull String[]`, even if
we would like that to be the type once it is fully initialized.
(However, one can cast `array` to the type `@NonNull String[]` once the array is full initialized if desired.
For example one could write the following:
```
/*@ non_null @*/ String[] nna = array;
```
and then OpenJML will verify that the array `nna` can be proven to have all non-null elements (always).
)

An example that initializes a non-null array of non-null (empty) strings is shown in the constructor of the following, which verifies. 

```Java
{% include_relative T_NonNullArrayInit.java %}
```

The above may seem to have a lot of assumptions, but that is because we are not yet using the full power of JML. Using `maintaining` clauses [to specify the loop](Loops), as well as [preconditions](Preconditions) and [postconditions](Postconditions) we can produce the more reasonable Java + JML shown below.
(See the section on [visibility](Visibility) for the meaning of the `spec_public` annotation.)

```Java
{% include_relative T_NonNullArrayInitFullJML.java %}
```

## Changing the default

As stated above, JML applies a default `non_null` modifier where no `non_null` or `nullable` indication is otherwise given.
However, this default can be changed.
The modifiers `non_null_by_default` or `nullable_by_default`, 
or their equivalent annotations `@NonNullByDefault` and `@NullableByDefault` (from the package `org.jmlspecs.annotation`), can be applied to either:
* a method, in which case the given default is applicable to all types named in the method and its specification, or
* a class, in which case the altered default applies to all types named in the class, recursively (i.e., including all types of fields and methods and nested classes).

In addition, tools may provide ways to set the global default. OpenJML has command-line options `--nonnull-by-default` and `--nullable-by-default` that set the default for all the files being analyzed. It is generally preferable to use explicit defaults at the class or method level, because using global tool options may affect files (like library specification files) that are expecting the normal non-null default to apply.

For example,
```
{% include_relative T_NullnessDefault.java %}
```
verifies because `s` is a `@NonNull String` so the dereference in `s.hashCode` is OK. But the code
```
{% include_relative T_NullnessDefault2.java %}
```
produces a verification error
```
{% include_relative T_NullnessDefault2.out %}
```
because at the dereference of `s` it cannot be proven that `s` is non-null, because the default for the type in the formal parameter declaration is now `nullable`.

## **[Exercises](https://www.openjml.org/tutorial/exercises/NullnessEx.html)**

Follow the link in the above heading to work on the exercises on this topic.

## Resources
+ [T_Nullness1 file](T_Nullness1.java)
+ [T_Maybe file](T_Maybe.java)
+ [T_NonNullArrayInit file](T_NonNullArrayInit.java)
+ [T_NonNullArrayInitFullJML file](T_NonNullArrayInitFullJML.java)
+ [T_NullnessDefault file](T_NullnessDefault.java)
+ [T_NullnessDefault2 file](T_NullnessDefault2.java)
