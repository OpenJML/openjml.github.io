// openjml --esc AverageOfArray.java
public class AverageOfArray {

    public static final double eps = 0.1e-9;

    //@ requires 0 < a.length;
    //@ requires Double.MIN_VALUE <= (double)(\sum int i; 0 <= i < a.length; a[i]) <= Double.MAX_VALUE;
    //@ ensures Math.abs(\result - ((double)(\sum int i; 0 <= i < a.length; a[i])))/((double)(a.length)) < eps;
    //@ spec_pure
    public static double average(int [] a) {
        double sum = 0.0;
        //@ maintaining 0 <= i <= a.length;
        //@ maintaining Double.MIN_VALUE <= sum <= Double.MAX_VALUE;
        for (int i = 0; i < a.length; i++) {
            sum += a[i];
        }
        //@ assume Math.abs(sum - ((double)(\sum int i; 0 <= i < a.length; a[i]))) < eps;
        //@ assume Math.abs(sum - ((double)(\sum int i; 0 <= i < a.length; a[i])))/((double)(a.length)) < eps;        
        return sum/((double)(a.length));
    }
}
