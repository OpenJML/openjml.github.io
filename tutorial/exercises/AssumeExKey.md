---
title: JML Tutorial - Exercises - Assume Statements
---
# Assume Statements Exercises Key:
## [Assume Statements Tutorial](https://www.openjml.org/tutorial/AssumeStatement)

## **Question 1**
One way to write assume statements that make the code verify is as follows.
```Java
    public int[] reverseArray(int[] a) {
        //@ assume a != null
        int len = a.length;
        int[] b = new int[len];
        
        for (int i = 0; i < a.length; i++) {
            //@ assume 0 <= i < a.length;
            //@ assume 0 <= len-1 < a.length;
            b[(len-i)-1] = a[i];
            len--;			
        }
        //@ assert b.length == a.length;
        return b;
    }
```

The `reserseArray` method stores the length of array `a` and creates a new integer array `b`. Then a for-loop runs from 0 up to `a.length`, and within the for-loop each element of `a` is copied into the appropriate place in `b`. This will set the last index of `b` to the first element in `a`. After the value of `b` is set at `len-1`, `len` is decremented by 1. This will cause a lot of warnings if we do not specify that both `i` and `(len-i)-1` are in the valid range of zero to `a.length`. So we need to include this as an assumption anytime we have a loop and need to ensure that we are not going out of bounds. Note that there are better ways of handling loops which we will see in the "[Specifying Loops](https://www.openjml.org/tutorial/Loops)" tutorial, but for now we will handle loops using the `assume` clause. 
```Java
//@ ensures \result.length == a.length;
public int[] reverseArray(int[] a) {
	int len = a.length;
	int[] b = new int[len];

	for (int i = 0; i < a.length; i++) {
		//@ assume 0 <= i < a.length;
		//@ assume 0 <= len-1 < a.length;
		b[len - 1] = a[i];
		len--;			
	}
	//@ assert b.length == a.length;
	return b;
}
```

## **Question 2**
The [given code](AssumeDebug.java) is supposed to swap the values of its arguments into the fields `a` and `b`, but JML will complain that it has overflow and uderflow errors. Why would overflow or underflow errors cause problems with the code?
One way to fix the code is as follows.

```Java
public class AssumeDebug {
    private /*@ spec_public @*/ int a;
    private /*@ spec_public @*/ int b;

    /** swap without using a temporary variable **/
    public void swap(int x, int y) {
        // add an assume statement (or several) below
        //@ assume Integer.MIN_VALUE <= x+y <= Integer.MAX_VALUE;

        a = x;
        b = y;
        //@ assert a == x && b == y;

        a = a + b;
        b = a - b;
        a = a - b;

        //@ assert a == y && b == x;
    }
}
```
It turns out that only one assumption is needed to make the code verify. This is because if `a+b` does not overflow or underflow, then neither will the other assignment statements. Do you see why? (Think about the values in the fields `a` and `b` at each step.)

## **Question 3**

Given [the code in the question](AssumeExample2.java), we are to use `assume` clause(s) to find where in the code the error is, as the method will throw excpetions in some cases.  First, let's break down what the method is doing. The method is testing each element of the array against the next element. The assumption at the beginning that `a != null` is actually the default in JML, so is only written explicity for use in this tutorial; it would not need to be stated at all. The two assert statements that use `\exists` and `\forall` expressions, (see [JML Expressions](https://www.openjml.org/tutorial/Expressions) for details on these expressions) say that if two elements are out of order, then the function returns false, and it only returns true if all elements are ordered in a non-decreasing fashion.

If one looks at the error messages that OpenJML produces, then one can see that there is a problem with an index being possibly negative in the if-statement. What is being assumed by the code here?  Could you write a combination of code and some assume statements to validate that assumption?

Why isn't the last assertion verified?  What assumption is needed (and also true) that would make it verify?

The following is a version of the code that solves these problems.

```Java
public class AssumeExample2 {
    public boolean isSortedIncreasing(int[] a) {
        //@ assume a != null; // implicit in JML, so not needed
 
        if (a.length <= 1) {
            return true;
        }

        int i = 0;

        while (i < a.length-1) {
            // first assume below
            //@ assume 0 <= i;
            if (a[i] > a[i+1]) {
                //@ assert (\exists int k; 0 <= k < a.length-1; a[k] > a[k+1]);
                return false;
            }
 
            i = i+1;
        }
        // second assume (or several) below
        //@ assume i <= a.length-1;
        //@ assume (\forall int k; 0 <= k < i; a[k] <= a[k+1]);

        //@ assert (\forall int k; 0 <= k < a.length-1; a[k] <= a[k+1]);
        return true;
    }
}
```

The first assume makes sure that the value of `i` is not negative; since i can be assigned in the loop, an overflow could make it negative, but this assumption prevents that.

The second (and third) assume statements are needed because (without a [loop invariant](https://www.openjml.org/tutorial/Loops)) exiting the loop does not carry over the value of `i` from the loop to the statements after it. These two assumptions are essentially what one would use for a loop invariant. (The variable `i` is not declared in a `for` loop, but declared outside the loop, so it is still available for use after the loop.)


## **Resources:**
+ [Assume Statements Exercises](AssumeEx.md)

