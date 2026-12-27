---
title: JML Tutorial - Exercises - Assume Statements
---
# Assume Statements Exercises:
## [Assume Statements Tutorial](https://www.openjml.org/tutorial/AssumeStatement)

## **Question 1**
**Given the code below, write assume statements (or a single assume statement) needed to verify the code, where the comments indicate.** (Sometimes it is helpful to write two separate `assume` or `assert` statements, to make debugging easier, instead of combining them with a conjunction such as `&` or `&&`).
```Java
    public int[] reverseArray(int[] a) {
        //@ assume 0 < a.length;
        int len = a.length;
        int[] b = new int[len];
        
        for (int i = 0; i < a.length; i++) {
            // first assume here (or both combined)
            // second assume here
            b[len-1] = a[i];
            len--;			
        }
        //@ assert b.length == a.length;
        return b;
    }
```
**Learning Objectives:** 
+ Understand how `assume` can be used for loops

## **Question 2**
**The following code is supposed to swap its arguments and place them in the instance fields `a` and `b` so as to make the final assertion true. However, it has several verification errors. Add an assume statement that will allow the code to verify. Is that the only assumption needed? (See the lesson on [preconditions](https://www.openjml.org/tutorial/Preconditions) for how to make that assumption visible to clients.)
```
{% include_relative AssumeDebug.java %}
```

**Learning Objectives:** 
+ Understand how `assume` can be used for debugging 
+ Understand the relationship between `assume` and `assert`
+ Understand the differences between `assume` and `assert`

## **Question 3 (Extra Credit)**
The following is a challenging question, and should only be done by those who already understand [quantified expressions](https://www.openjml.org/tutorial/Expressions) and [how to specify loops](https://www.openjml.org/tutorial/Loops).
Consider the following code, which is suppose to return true when the argument array `a` is sorted in non-decreasing order; however, this code does not verify and is not correct.
```
{% include_relative AssumeExample2.java %}
```
Using assume statements (instead of loop specifications), correct the code above and get it to verify.

## **[Answer Key](AssumeExKey)**

## **[All exercises](https://www.openjml.org/tutorial/exercises/exercises)**

## Resources
+ [Question 1 Java](AssumeExample1.java)
+ [Question 2 Java](AssumeDebug.java)
+ [Question 3 Java](AssumeExample2.java)
+ [All exercises](https://www.openjml.org/tutorial/exercises/exercises)
