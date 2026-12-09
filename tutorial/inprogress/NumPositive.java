// openjml --esc NumPositive.java
public class NumPositive {

    //@ requires (\num_of int i; 0 <= i < a.length) <= Integer.MAX_VALUE;
    //@ ensures \result == (\num_of int i; 0 <= i < a.length; 0 < a[i]);
    //@ spec_pure
    public static int of(int [] a) {
        int count = 0;
        //@ maintaining 0 <= i <= a.length;
        //@ maintaining count == (\num_of int j; 0 <= j < i; 0 < a[i]);
        //@ maintaining 0 <= count < Integer.MAX_VALUE;
        //@ decreasing a.length - i;
        for (int i = 0; i < a.length; i++) {
            if (0 < a[i]) {
                count++;
            }
        }
        return count;
    }
}
